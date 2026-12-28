#!/usr/bin/env python3
"""Second derivation of the circular moment certificate with Arb ball arithmetic.
Requires python-flint. Does not call the primary verifier or floating search."""

from flint import ctx, arb as A, arb_mat as Mat
from functools import lru_cache, reduce
from itertools import pairwise
from sys import argv
import lzma
import time

ctx.prec = 100
ZERO = A(0)
ONE = A(1)


def require(cond):
    if not cond:
        raise ArithmeticError("comparison failed or undetermined")


def max_ball(seq):
    return reduce(A.max, seq)


def min2(a, b):
    return a.min(b)


def parabola(a, b, lo, h):
    # If the stationary point is a minimum, project it onto the interval.
    if a > 0:
        q = (-b / (2 * a)).min(h).max(lo)
        return q * (a * q + b)
    if a <= 0:
        return min2(lo * (a * lo + b), h * (a * h + b))
    return (a * lo.union(h) + b) * lo.union(h)


@lru_cache(maxsize=10)
def constants(n, m):
    r = m - n
    sine = [(A(j) / (r + 1)).sin_pi() for j in range(1, r + 1)]
    norm = sum(a * a for a in sine)
    tau = [sum(a * b for a, b in zip(sine, sine[j:])) / norm for j in range(n + 1)]
    require(all(t > 0 for t in tau))
    ang = [(A(2 * j) / m).sin_cos_pi() for j in range(m)]
    trig = Mat(
        [
            [ang[(j * x) % m][u] for x in range(m)]
            for u in (1, 0)
            for j in range(1, n + 1)
        ]
    )
    C = [
        [ang[(j * x) % m][1] / tau[j] for x in range(m // 2 + 1)] for j in range(n + 1)
    ]
    h = [[ZERO] * (m // 2 + 1), [ZERO] * (m // 2 + 1), C[0], [2 * t for t in C[1]]]
    for j in range(4, n + 1):
        h.append([2 * (a + b) - c for a, b, c in zip(C[j - 2], h[j - 2], h[j - 4])])
    return tau, trig, Mat(h[3:])


@lru_cache(maxsize=65536)
def angle(i, T):
    return (A(i) / T).sin_cos_pi()


def on_arc(X, Y, lo, r, T):
    # Rotate separator into coordinates with the arc bisector horizontal.
    s, c = angle(lo + r, T)
    b, d = angle(r - lo, T)
    x = X * c + Y * s
    y = Y * c - X * s
    norm = A(X * X + Y * Y).sqrt()
    if r == lo:
        return x
    if -x < norm * d:
        return x * d - abs(y) * b
    return -norm


def check_block(stream, header):
    n, m, k, c, lo, hi = header
    require(3 <= k <= n and 5 <= n < m // 2 and m % 2 == 0 and 0 < c < 500000000)
    tau, PM, RM = constants(n, m)
    w = 2 * A.pi() * 100000 / 279631
    base = [2 * A(c) / 10**9 * (j * w).sinc() for j in range(n + 1)]
    R = 1 - base[0]
    D = R + base[2]
    J = D.sqrt()
    tmin = max_ball(
        [ZERO] + [base[1] - base[j] - (j * j // 4) * D for j in range(3, n + 1, 2)]
    ).sqrt()
    tmax = (R + base[1]).sqrt()
    lo = tmin.max(A(lo) / 10**6)
    u = tmax.min(A(hi) / 10**6)
    require(lo < u)
    band = next(stream).split()
    require(band[0] == b"W" and len(band) == 5 + 2 * (n - 2))
    q, lw, hw, wt, *choices = map(int, band[1:])
    require(4 <= q <= n and q % 2 == 0 and 0 <= lw < hw and 0 <= wt <= 10**6)
    wlo = A(lw) / 10**9
    whi = A(hw) / 10**9
    weight = A(wt) / 10**6

    def support(f, scale):
        return f * (whi if f >= 0 else wlo) + scale

    def aux(j, sgn, c):
        mult = A(c) / (2**36)
        peak = max_ball(
            [ZERO]
            + [sgn * RM[j - 3, k] - mult * RM[q - 3, k] for k in range(m // 2 + 1)]
        )
        return support(mult, D * peak)

    bounds = []
    for j in range(3, n + 1):
        offset = base[j] + (-base[1] if j % 2 else R)
        lower = offset + (lo * lo if j % 2 else 0) - (j * j // 4) * D
        upper = (
            (base[j] + R).min(offset + u * u + (j * j // 4) * D)
            if j % 2
            else base[j] + R
        )
        lower = lower.max(
            offset + (lo * lo if j % 2 else 0) - aux(j, 1, choices[2 * (j - 3)])
        )
        upper = upper.min(
            offset + (u * u if j % 2 else 0) + aux(j, -1, choices[2 * (j - 3) + 1])
        )
        require(lower <= upper or lower.overlaps(upper))
        bounds.append((offset, lower.max(ZERO).sqrt(), upper.max(ZERO).sqrt()))
    T = k * (1 << 36)
    root = [(0, T)] * (n + 1)
    root[1] = (0, T // (2 * k))
    root[k] = (0, 0)
    todo = [root]
    leaves = 0
    least = None
    group = []

    def replay(batch):
        nonlocal least
        p = Mat([row[0] for row in batch]) * PM
        q = Mat([row[1] for row in batch]) * RM
        for row, P, Q in zip(batch, p.tolist(), q.tolist()):
            _, _, x, y, scale, shift = row
            m = max_ball(Q)
            # Quadratic dependence on t and on the second modulus.
            diff = (
                shift
                + parabola(scale, x, lo, u)
                + parabola(m, y, ZERO, J)
                - m * D
                - max_ball(P)
            )
            require(diff > 0)
            least = diff if least is None else least.min(diff)

    while todo:
        arcs = todo.pop()
        line = next(stream).split()
        if line[0] == b"S":
            j, *cuts = map(int, line[1:])
            require(1 <= j <= n and len(cuts) in (3, 4))
            L, H = arcs[j]
            require(cuts[-1] - cuts[0] == H - L and ((H - L) == T or cuts[0] == L))
            for a, b in reversed(list(pairwise(cuts))):
                require(a < b)
                z = arcs.copy()
                z[j] = (a, b)
                todo.append(z)
            continue
        require(line[0] == b"L" and len(line) == 2 * n + 2)
        leaves += 1
        mult = A(int(line[1])) / (2**16)
        v = list(map(int, line[2:]))
        wgt = [on_arc(v[i], v[i + n], *arcs[i + 1], T) * tau[i + 1] for i in range(n)]
        alpha = []
        const = ZERO
        for f, (b, L, U) in zip(wgt[2:], bounds):
            if f < 0:
                slope = (ONE - weight) * L + weight * U
                a = f / (2 * slope)
                const += a * (slope * slope + b)
            else:
                a = f / (L + U)
                if f >= 0:
                    const += a * (L * U + b)
                else:
                    const += a * b + parabola(-a, f, L, U)
            alpha.append(a)
        # q even, so the change below leaves the sum on odd indices fixed.
        alpha[q - 3] -= mult
        const -= support(mult, 0)
        group.append((v, alpha, wgt[0], wgt[1], sum(alpha[::2]), const))
        if len(group) >= 64:
            replay(group)
            group = []
    if group:
        replay(group)
    require(next(stream).strip() == b"E" and leaves > 0)
    return tmin, tmax, leaves, least, q, lw, hw, D * (q * q // 4)


def main(files):
    when = time.monotonic()
    key = None
    rects = []
    count = 0
    for name in files:
        with (
            lzma.open(name, "rb") if name.endswith(".xz") else open(name, "rb")
        ) as stream:
            for first in stream:
                require(first.split()[0] == b"B")
                h = tuple(map(int, first.split()[1:]))
                n, m, k, c, lo, hi = h
                a, b, leaves, lower, q, lw, hw, top = check_block(stream, h)
                require(c == 410420000)
                if key is None:
                    key = c, q
                require(key == (c, q))
                rects.append((lo, hi, lw, hw))
                count += leaves
                print(
                    lo,
                    hi,
                    lw,
                    hw,
                    leaves,
                    "min",
                    lower / 2**32,
                    "s",
                    round(time.monotonic() - when, 1),
                    flush=True,
                )
    require(count > 0)
    # Check one vertical strip at a time, independently of the tree ordering.
    levels = sorted({0} | {x for r in rects for x in r[2:]})
    require(levels[-1] >= 10**9 * top)
    for left, right in pairwise(levels):
        if left >= 10**9 * top:
            continue
        pos = a * 10**6
        for start, end in sorted(
            (x, y) for x, y, z, t in rects if z <= left and t >= right
        ):
            if pos >= start:
                pos = pos.max(A(end))
        require(pos >= 10**6 * b)
    print("PASS", c, "/ 10^9,", count, "independent Arb checks")


if __name__ == "__main__":
    main(argv[1:])
