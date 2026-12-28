"""Rational checks for the one-atom local maximum. Python >= 3.10, no dependencies.

The spline dictionary represents a compactly supported function, up to values
at its knots, as a sum of coefficients times (t-x)_+^k. For k=0 we take the
right-continuous step. Reflection is used only for compactly supported inputs.
Multiplication of two splines means convolution. Differentiation discards jumps.
"""

from math import comb, factorial
from collections import defaultdict
from fractions import Fraction as Q
import json
from itertools import pairwise
from pathlib import Path


def combf(n, i):
    return Q(comb(n, i))


class Spline:
    def __init__(self, J):
        self.J = {p: v for p, v in J.items() if v}
        self.knots = sorted(set(x for x, k in self.J))
        self.d = max([0] + [k for x, k in self.J])

    @classmethod
    def from_b(cls, knots, C):
        j = defaultdict(Q)
        for (a, b), c in zip(pairwise(knots), C, strict=True):
            d = len(c) - 1
            for k in range(d + 1):
                w = combf(d, k) / (b - a) ** k
                j[a, k] += w * c[0]
                j[b, k] -= w * c[-1]
                c = [v - u for u, v in pairwise(c)]
        return cls(j)

    def ref(self):
        return Spline({(-x, k): (-1) ** (k + 1) * v for (x, k), v in self.J.items()})

    def __add__(self, b):
        if not isinstance(b, Spline):
            b = Spline({(Q(0), 0): b})
        j = defaultdict(Q, self.J)
        for k, v in b.J.items():
            j[k] += v
        return Spline(j)

    def __neg__(self):
        return self * (-1)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        if not isinstance(b, Spline):
            return Spline({k: v * b for k, v in self.J.items()})
        j = defaultdict(Q)
        for (x, k), v in self.J.items():
            for (y, ell), u in b.J.items():
                n = k + ell + 1
                j[x + y, n] += v * u * Q(factorial(k) * factorial(ell), factorial(n))
        return Spline(j)

    def at(self, x):
        return sum((v * (x - y) ** k for (y, k), v in self.J.items() if x >= y), Q(0))

    def mass(self, a, b):
        return sum(
            v * (max(Q(0), b - x) ** (k + 1) - max(Q(0), a - x) ** (k + 1)) / (k + 1)
            for (x, k), v in self.J.items()
        )

    def diff(self):
        return Spline({(x, k - 1): v * k for (x, k), v in self.J.items() if k})

    def pieces(self, a, b):
        """Polynomial pieces in Bernstein basis."""
        v = defaultdict(lambda: [Q(0)] * (self.d + 1))
        for (x, k), z in self.J.items():
            v[x][k] = z
        c = [Q(0)] * (self.d + 1)
        for x, y in pairwise(sorted({a, b} | {z for z in self.knots if z <= b})):
            h = y - x
            c = [u + w for u, w in zip(c, v[x])]
            if x >= a:
                bcl = [
                    sum(
                        c[k] * h**k * Q(comb(j, k), comb(self.d, k))
                        for k in range(j + 1)
                    )
                    for j in range(self.d + 1)
                ]
                yield x, y, bcl
            c = [
                sum(c[k] * h ** (k - j) * comb(k, j) for k in range(j, self.d + 1))
                for j in range(self.d + 1)
            ]

    def bounds(self, a, b):
        A = [z for _, _, cc in self.pieces(a, b) for z in cc]
        return min(A), max(A)

    def certify(self, a, b):
        lo, r = self.bounds(a, b)
        return max(-lo, r)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def verify(filename):
    s, L, T, k, pp, qq, uu = json.loads(filename.read_text(encoding="ascii"))
    for value in [s, L, T, *k, *[x for f in (pp, qq, uu) for row in f for x in row]]:
        require(type(value) is int, "integers required")
    require((s, L, T) == (160197160517, 10**12, 2546936671419), "reference point")
    require(k[0] == s and k[-1] == L and all(u < v for u, v in pairwise(k)), "knots")
    require(pp[0][0] == 0 and pp[-1][-1] == T, "p endpoints")
    for f in [pp, qq, uu]:
        require(len(f) == len(k) - 1 and all(len(row) == 8 for row in f), "dimension")
        require(all(a[-1] == b[0] for a, b in pairwise(f)), "continuity")
    s = Q(s, L)
    T = Q(T, L)
    K = [Q(x, L) for x in k]

    def build(C):
        return Spline.from_b(K, [[Q(x, L) for x in row] for row in C])

    p, q, u = map(build, [pp, qq, uu])
    R = p * p.ref()
    B = p * (q.ref() + q)
    A = p * u.ref() + p.ref() * u

    def bound(label, a, lo, r):
        v, w = a
        require(v >= Q(lo) and w <= Q(r), label)

    bound("p", p.bounds(s, 1), "0", "2.55")
    bound("p slope", p.diff().bounds(s, 1), "-1e-9", "5.53")
    bound("q", q.bounds(s, 1), ".101", ".815")
    require(q.at(s) < Q(".102"), "q at onset")
    bound("q slope", q.diff().bounds(s, 1), "-2", "2")
    bound("u", u.bounds(s, 1), "-1.04", "1.2")
    bound("B left", (-B.diff()).bounds(Q(".159"), Q(".64")), ".44", "2")
    bound("B right", (-B.diff()).bounds(Q(".999"), Q(1)), "-1.74", "-1.72")
    bound("gap", (R - T).bounds(Q(".15"), s), "0", ".1")
    bound("onset", (-R.diff()).bounds(Q(".15"), Q(".161")), "4.7", "4.90")
    pMass = p.mass(0, 1)
    uMass = u.mass(0, 1)
    require(p.at(Q(".64")) > Q("2.279"), "height")
    require(pMass < Q("1.492") and R.at(0) < Q("1.8") ** 2, "p norms")
    require(Q(".489") < uMass < Q(".490"), "derivative integral")
    require(abs(1 + pMass - 2 * T * uMass) < Q("4e-12"), "stationarity")
    for label, v, e in [
        ("p", p + R - T, "2e-11"),
        ("q", q + B - 1, "4e-11"),
        ("u", u + A - 1, "4e-11"),
    ]:
        require(v.certify(s, Q(1)) < Q(e), label + " residual")
    require((q * (u * u.ref())).at(Q(0)) < 0, "curvature")
    require((q.ref() + B).bounds(Q(-1), -s)[1] < Q(".869"), "negative lags")
    require(B.bounds(Q(1), Q(2))[1] < Q(".957"), "positive lags")
    period = Q("2.79631")
    shifted = Spline({(x - period, k): v for (x, k), v in B.J.items()})
    require((q.ref() + B + shifted).bounds(-Q(1), 2 - period)[1] < Q(".826"), "circle")
    require((-R.diff()).bounds(Q(0), Q(".18"))[0] > Q("3.2"), "reference slope")
    require(p.bounds(Q(".18"), Q(1))[0] > Q(".098"), "reference positive")
    print("PASS  rational spline inequalities")
    coercivity(p)
    return p


def coercivity(p):
    # Cell values at the midpoints of [i/100,(i+1)/100].
    # H is 2*n*scale times (0.62*I + K_mid/n). Use the zero right limit at 1.
    n = 100
    scale = 10**5
    start = 15
    vals = [p.at(Q(i, n)) * scale // 1 for i in range(2 * n + 1)]
    H = [
        [
            (62 * 2 * n * scale // 100 if i == j else 0)
            + 2 * vals[i + j + 1]
            + vals[abs(i - j)]
            for j in range(start, n)
        ]
        for i in range(start, n)
    ]
    old = 1
    for i in range(len(H)):
        d = H[i][i]
        require(d > 0, "nonpositive leading minor")
        for j in range(i + 1, len(H)):
            for k in range(i + 1, len(H)):
                v, r = divmod(d * H[j][k] - H[j][i] * H[i][k], old)
                require(r == 0, "Bareiss division")
                H[j][k] = v
        old = d
    print("PASS  85 positive leading minors")


def build(D, S, T, P, U):
    n = len(P)
    a = [{} for _ in range(2 * n)]
    # For every k store actual jumps times D and predicted interior jumps times D^2.
    for k in range(n):
        a[k][S] = (P[k], U[k])
    a[0][D] = (-T, -D)
    pred = [{} for _ in range(2 * n)]
    for k in range(1, 2 * n):
        vals = pred[k]
        for j in range(max(0, k - n), min(k, n)):
            i = k - 1 - j
            sign = 1 - 2 * (j % 2)
            for x, (m, u) in a[i].items():
                if x <= 2 * S:
                    continue
                for y, (b, v) in a[j].items():
                    r = x - y
                    if r <= S:
                        continue
                    p0, u0 = vals.get(r, (0, 0))
                    vals[r] = p0 + sign * m * b, u0 + sign * (u * b + m * v)
        if k < n:
            for x, (m, u) in vals.items():
                p0 = (m + D // 2) // D
                u0 = (u + D // 2) // D
                if p0 or u0:
                    a[k][x] = p0, u0
    return a, pred


def powers(r, D, M, count):
    # Lower approximation to M*(r/D)^k / k! with error at most k.
    w = [M]
    for k in range(1, count + 1):
        w.append((r * w[-1]) // (k * D))
    return w


def assess(D, S, T, P, U):
    a, pred = build(D, S, T, P, U)
    n = len(P)
    M = D << (5 * n)
    X = set().union(*(z.keys() for z in a + pred))
    weights = {x: powers(x - S, D, M, 2 * n) for x in X}

    def estimates(c):
        mismatch = [0] * n
        err = [0] * n
        sup = deriv = integral = width = defect = 0
        for k, terms in enumerate(a):
            sign = 1 - 2 * (k % 2)
            for x, z in terms.items():
                b = z[c]
                w = weights[x]
                sup += abs(b) * (w[k] + k)
                if k:
                    deriv += abs(b) * (w[k - 1] + k - 1)
                integral -= sign * b * w[k + 1]
                width += abs(b) * (k + 1)
                for j in range(k + 1):
                    mismatch[j] += (-1 if (k - j) % 2 else 1) * b * w[k - j]
                    err[j] += abs(b) * (k - j)
            for x, z in pred[k].items():
                e = terms.get(x, (0, 0))[c] * D - z[c]
                defect += abs(e) * (weights[x][k] + k)
        zero = sum(
            Q(abs(v) + e, factorial(j)) for j, (v, e) in enumerate(zip(mismatch, err))
        ) / (D * M)
        return (
            zero,
            Q(sup, D * M),
            Q(deriv, D * M),
            Q(integral, D * M),
            Q(width, D * M),
            Q(defect, D * D * M),
        )

    jp, bp, dp, pm, pe, fp = estimates(0)
    ju, bu, du, um, ue, fu = estimates(1)
    Fp = fp + bp * jp
    Fu = fu + bp * ju + bu * jp
    R = abs(1 + pm - 2 * Q(T, D) * um) + pe + 2 * Q(T, D) * ue
    on = jp + abs(Q(P[0], D))
    return a, (jp, bp, dp, pm, pe, Fp, ju, bu, du, um, ue, Fu, R, on)


def compare_check(D, S, T, a, n, p):
    # Bound a'' on open cells and all first-derivative jumps inside (r,1).
    M = D << (5 * n)
    terms = {}
    maxjump = 0
    for k, vals in enumerate(a):
        for x, (m, u) in vals.items():
            if x <= S:
                continue
            if k == 1:
                maxjump += abs(m)
            terms.setdefault(x, []).append((k, m))
    width = 0
    for x, z in terms.items():
        w = powers(x - S, D, M, n)
        for k, m in z:
            if k >= 2:
                width += abs(m) * (w[k - 2] + k - 2)
    require(width < 150 * M * D and 1000 * maxjump < D, "second derivative and jumps")
    N = 96
    for i in range(N + 1):
        y = S * N + i * (D - S)
        # Right-hand expansion, with limiting value from the left at 1.
        v = err = 0
        for x, z in terms.items():
            h = x * N - y
            if h < 0:
                continue
            w = powers(h, D * N, M, n)
            for k, m in z:
                v -= (-1 if k % 2 else 1) * m * w[k]
                err += abs(m) * k
        ref = p.at(Q(y, D * N)) if i < N else Q("2.546936671419")
        require(abs(Q(v, D * M) - ref) + Q(err, D * M) < Q("1e-4"), "grid")
    print("PASS  grid comparisons and derivative bounds")


def high_precision(filename, p):
    D, S, T, P, U = json.loads(filename.read_text(encoding="ascii"))
    for v in [D, S, T, *P, *U]:
        require(type(v) is int, "integer jumps required")
    require(D > 0 and len(P) == len(U) > 1, "scale or length")
    r = Q(S, D)
    t = Q(T, D)
    require(0 < r - Q(".160197160517") < Q("1e-12"), "onset")
    require(abs(t - Q("2.546936671419")) < Q("1e-12"), "parameter")
    a, (jp, bp, dp, pm, pe, Fp, ju, bu, du, um, ue, Fu, R, on) = assess(D, S, T, P, U)
    eps = Q("1e-104")
    require(max(Fp, on, pe) < eps, "primal residual")
    require(jp < eps and bp < 9 and dp < 35, "uniform bounds")
    require(max(Fu, ue, R) < Q("1e-60") and bu < 17, "derivative residual")
    require(Q("1.49") < pm < Q("1.50"), "mass")
    print("PASS  high precision residuals including the full convolution tails")
    compare_check(D, S, T, a, len(P), p)
    numerator = int(
        "4103781957225154566209597054434251857438050263112890056497048678810129421334636306551746060449284830"
    )
    floor = Q(numerator, 10**100)
    ceil = floor + Q(1, 10**100)
    require((t - 3 * eps) / (1 + pm + 4 * eps) ** 2 > floor, "direct lower bound")
    require(t / (1 + pm + 7 * eps) ** 2 > floor, "local lower bound")
    require(t / (1 + pm - 10 * eps) ** 2 + Q("1e-110") < ceil, "local upper bound")
    print("PASS  direct lower bound and local maximum to 100 decimal places")
    print("0." + str(numerator) + " < C_local < 0." + str(numerator + 1))


if __name__ == "__main__":
    ref = verify(Path(__file__).with_name("data7.json"))
    high_precision(Path(__file__).with_name("jumps.json"), ref)
