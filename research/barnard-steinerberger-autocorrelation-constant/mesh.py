#!/usr/bin/env python3
"""Propose the affine minorants used by (5). Search only, never proof.
Invocation from run.py supplies n,m,c,t0,t1,w0,w1,beta,eta,shift,reg.
"""

import json
from pathlib import Path
import math
import sys
import warnings

import numpy as np
from scipy import sparse
from scipy.optimize import linprog, OptimizeWarning

# Some versions of SciPy forward the threads option to HiGHS with a warning.
warnings.filterwarnings(
    "ignore",
    message="Unrecognized options detected.*threads.*",
    category=OptimizeWarning,
)


def profile(n):
    # Magnitudes of a known one-atom example, only used for tangent choices.
    data = json.loads(Path(__file__).with_name("data7.json").read_text())
    scale = data[1]
    knots = np.array(data[3]) / scale
    x = (np.arange(8192) + 0.5) / 8192
    p = np.zeros_like(x)
    for a, b, coef in zip(knots, knots[1:], data[4]):
        mask = (x >= a) & (x < b)
        u = (x[mask] - a) / (b - a)
        p[mask] = sum(
            v / scale * math.comb(7, k) * u**k * (1 - u) ** (7 - k)
            for k, v in enumerate(coef)
        )
    return np.array(
        [
            abs(1 + np.mean(p * np.exp(2j * np.pi * k * x / 2.79631)))
            / (1 + np.mean(p))
            for k in range(n + 1)
        ]
    )


def mesh(B, r, Q, F, prob, reg):
    # The first LP estimates the lower end of the range where fine
    # subdivision helps. The mesh still covers every possible radius.
    k = len(Q)
    h = linprog(
        [1] + [0] * 5,
        A_ub=np.c_[-np.ones(k), F.T],
        b_ub=Q,
        bounds=[(None, None)] + [(0, None)] * 5,
        method="highs",
        options={"threads": 1},
    )
    if not h.success:
        raise RuntimeError(h.message)
    low = np.sqrt(max(0, -h.fun - 0.0005))
    high = np.sqrt(B)
    count = int(np.clip(np.ceil((high - low) / 0.009), 3, 18))
    knots = np.unique(
        np.rint(np.r_[0, np.linspace(max(0.025, low), high + 0.0005, count + 1)] * 1e7)
    )
    a = knots[:-1, None] / 1e7
    b = knots[1:, None] / 1e7
    # For each sampled column bound the loss from the tangent to
    # the minimum of all the affine functions. Minimize a weighted
    # average of these bounds plus reg times their maximum.
    loss = (Q + r * r) / (2 * r) - (Q + a * b) / (a + b)
    A = len(loss)
    eye = sparse.eye(k, format="csr")
    mat = sparse.hstack(
        [
            sparse.kron(np.eye(A), F.T),
            sparse.kron(np.ones((A, 1)), -eye),
            sparse.csr_matrix((k * A, 1)),
        ],
        format="csr",
    )
    add = sparse.hstack(
        [sparse.csr_matrix((k, A * 5)), eye, -np.ones((k, 1))], format="csr"
    )
    mat = sparse.vstack((mat, add), format="csr")
    cost = np.r_[np.zeros(A * 5), prob / sum(prob) + 0.04 / k, reg]
    h = linprog(
        cost,
        A_ub=mat,
        b_ub=np.r_[-loss.ravel(), np.zeros(k)],
        bounds=(0, None),
        method="highs-ds",
        options={
            "dual_feasibility_tolerance": 1e-8,
            "primal_feasibility_tolerance": 1e-8,
            "threads": 1,
        },
    )
    if not h.success:
        raise RuntimeError(h.message)
    weights = np.maximum(0, np.rint(h.x[: A * 5] * 1e10))
    print(len(knots), *map(int, knots), *map(int, weights))


def build(n, m, c, t0, t1, w0, w1, beta, eta, shift, reg):
    j = np.arange(n + 1)
    B = 1 - 2 * c + 2 * c * np.sinc(2 * j / 2.79631)
    D = B[1] - t0**2
    H = B[2]
    dlower = max(0, B[1] - t1**2)
    hint = profile(n)
    rad = np.maximum(
        0.009, hint**2 - shift * (j / n) ** 2 * max(0, (w0 + w1) / 2 - 0.0175)
    )
    r = np.round(np.sqrt(rad), 9)
    print(
        "A",
        -64,
        round(w0 * 1e9),
        round(w1 * 1e9),
        10**6,
        round(beta * 1e6),
        round(eta * 1e6),
        0,
        *[round(x * 1e9) for x in r[3:]],
    )
    K = m // 2 + 1
    theta = 2 * np.pi * np.arange(K) / m
    h = m - n + 1
    a = np.pi / h
    tap = (1 - (j + 1) / h) * np.cos(j * a) + np.sin((j + 1) * a) / np.sin(a) / h
    g = np.zeros((n + 1, K + 1))
    g[1, :K] = 1.0
    for j in range(2, n + 1):
        g[j, :K] = (
            2 * g[j - 1, :K] - g[j - 2, :K] + 2 * np.cos((j - 1) * theta) / tap[j - 1]
        )
    P = g[10:65:2].mean(0)
    x = (w1 + beta * H + eta * D) / (P + beta * g[2] + eta)
    x[-1] = 0
    Y = x * P / w1
    F = np.array([1 - Y, Y - w0 / w1, 1 - x * g[2] / H, 1 - x / D, (x - dlower) / D])
    Q = B[:, None] - x * g
    prob = np.r_[np.maximum(0, 0.34 - theta) * (1 - np.cos(theta)) / x[:-1], 0]
    prob = prob / sum(prob) * 0.8
    prob[-2:] += 0.1
    # Subsample to design the mesh. The C++ search and both checkers
    # use all the columns, including the last, zero-scale column.
    idx = np.unique(
        np.r_[
            np.arange(0, int(K * 0.17), max(1, K // 465)),
            np.arange(int(K * 0.17), K + 1, 13),
            K - 1,
            K,
        ]
    )
    for j in range(3, n + 1):
        mesh(B[j], r[j], Q[j, idx], F[:, idx], prob[idx], reg)


if __name__ == "__main__":
    build(*map(int, sys.argv[1:3]), *map(float, sys.argv[3:]))
