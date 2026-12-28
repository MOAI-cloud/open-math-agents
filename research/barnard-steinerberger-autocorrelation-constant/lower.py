#!/usr/bin/env python3
"""A two-polynomial lower certificate on the continuum. Python standard library."""

from fractions import Fraction as Q
from math import comb, factorial

SCALE = 10**8
C = Q(4103781, 10**7)
# Bernstein coefficients on the intervals [4,17], [17,21], [21,25].
profile = [
    (
        4,
        17,
        (0, 36264067, 78039236, 121610529, 162450409, 196399363, 221512672, 237605775),
    ),
    (
        17,
        21,
        (
            237605775,
            242557728,
            246656174,
            249896425,
            252285637,
            253843282,
            254600850,
            254600850,
        ),
    ),
    (21, 25, (254600850,)),
]


def verify():
    jumps = {}
    mass = Q(1)
    for lo, r, values in profile:
        if min(values) < 0 or not 0 < lo < r <= 25:
            raise ArithmeticError("profile")
        d = len(values) - 1
        mass += Q((r - lo) * sum(values), 25 * (d + 1) * SCALE)
        for j in range(d + 1):
            # Taylor coefficients at left and right from forward differences.
            f = Q(comb(d, j), (r - lo) ** j * SCALE)
            for x, v in [(lo, values[0]), (r, -values[-1])]:
                jumps[x, j] = jumps.get((x, j), 0) + f * v
            values = [a - b for b, a in zip(values, values[1:])]
    # a * (u-b)_+^j convolved with c * (u+d)_+^k.
    terms = dict(jumps)
    for (b, j), a in jumps.items():
        for (d, k), v in jumps.items():
            n = j + k + 1
            g = -((-1) ** k) * v * a * Q(factorial(k) * factorial(j), 25 * factorial(n))
            terms[b - d, n] = terms.get((b - d, n), 0) + g
    cuts = sorted({0, 25} | {b for b, j in terms if 0 < b < 25})
    D = max(k for _, k in terms)

    def certify(L, R, level=0):
        # Power basis at L for the interval u=L+(R-L)z, 0<=z<=1.
        c = [Q(0)] * (D + 1)
        c[0] = -C * mass**2
        for (b, j), v in terms.items():
            if b <= L:
                for k in range(j + 1):
                    c[k] += v * comb(j, k) * (L - b) ** (j - k) * (R - L) ** k
        # Power-to-Bernstein transform of degree D.
        m = min(
            sum(c[k] * comb(i, k) / comb(D, k) for k in range(i + 1))
            for i in range(D + 1)
        )
        if m > 0:
            return 1, m
        if level >= 25:
            raise ArithmeticError((L, R, m))
        mid = (L + R) / 2
        nl, al = certify(L, mid, level + 1)
        nr, ar = certify(mid, R, level + 1)
        return nl + nr, min(al, ar)

    parts = [certify(Q(lo), Q(r)) for lo, r in zip(cuts, cuts[1:])]
    print("Mass", mass, "cuts", cuts, "subintervals", sum(n for n, v in parts))
    print("Least Bernstein coefficient", min(v for n, v in parts))
    print("PASS: C1c >", C)


if __name__ == "__main__":
    verify()
