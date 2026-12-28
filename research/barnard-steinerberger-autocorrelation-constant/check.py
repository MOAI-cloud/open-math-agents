#!/usr/bin/env python3
"""Independent verifier for the circular moment upper bound. Only Python integers."""

import functools
from fractions import Fraction
from math import isqrt
import struct
import sys
import time
import lzma

S = 10**20
B = S * 10**12


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def atan_inv(n):
    v = sum(Fraction((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)) for k in range(60))
    return v, v + Fraction(1, 121 * n**121)


a, b = atan_inv(5)
c, d = atan_inv(239)
PI = (16 * a - 4 * d) * B // 1
check((16 * b - 4 * c) * B < PI + 1, "Machin enclosure")


def ceil(x, y):
    return -((-x) // y)


@functools.lru_cache(maxsize=16384)
def unit(lo, T):
    """Cos and sin of 2 pi lo/T, scaled by S, with error at most two."""
    q, r = divmod(4 * (lo % T), T)
    x = PI * r // (2 * T)
    v = B
    c = B
    s = 0
    for i in range(1, 49):
        v = v * x // (B * i)
        if i % 4 == 0:
            c += v
        if i % 4 == 1:
            s += v
        if i % 4 == 2:
            c -= v
        if i % 4 == 3:
            s -= v
    # x/B < 2. Argument error < 2/B. Each rounding contributes at
    # most exp(2)/B < 8/B to the sum. Taylor remainder < 2^49/49!.
    # Their sum is < 1/S.
    c = c * S // B
    s = s * S // B
    return ((c, s), (-s, c), (-c, -s), (s, -c))[q]


def divbox(lo, h, x, y):
    check(0 < x <= y and lo <= h, "bad interval quotient")
    return lo * S // (y if lo >= 0 else x), ceil(h * S, x if h >= 0 else y)


def tap(j, m):
    # m is the degree of the taper. Use the sine product identity.
    k = m + 2
    v = unit(j, 2 * k)[0]
    w = unit(j + 1, 2 * k)[1]
    u = unit(1, 2 * k)[1]
    a, b = divbox(w - 2, w + 2, u - 2, u + 2)
    return ((k - 1 - j) * (v - 2) + a) // k, ceil((k - 1 - j) * (v + 2) + b, k)


def sinc(j):
    # L = 279631/100000, frequency 2 pi/L.
    a = 2 * j * 100000
    t = 279631
    u = unit(j * 100000, t)[1]
    return divbox(u - 2, u + 2, a * PI * S // (t * B), ceil(a * (PI + 1) * S, t * B))


def quad(a, b, lo, h):
    """Lower bound for a x^2+b x with lo/S <= x <= h/S."""
    check(0 <= lo <= h, "invalid interval")
    if a > 0 and 2 * a * lo <= -b * S <= 2 * a * h:
        return -(b * b) // (4 * a)
    return min((a * lo + b * S) * lo, (a * h + b * S) * h) // (S * S)


class Grid:
    """Upper bound for a dot product on every grid point at once.
    Column entries are integer intervals in units 1/S. Kronecker
    substitution packs independent signed dot products into one integer.
    """

    def __init__(self, columns):
        self.m = len(columns[0])
        self.mid = []
        self.err = []
        self.mag = []
        self.width = 32
        self.base = 1 << (8 * self.width)
        self.offset = self.base // 2
        ones = 0
        for _ in range(self.m):
            ones = ones * self.base + 1
        self.bias = ones * self.offset
        for col in columns:
            check(
                len(col) == self.m and all(a <= b for a, b in col), "matrix dimension"
            )
            self.mid.append(
                sum(a << (8 * self.width * k) for k, (a, b) in enumerate(col))
            )
            self.err.append(max(b - a for a, b in col))
            self.mag.append(max(abs(a) for a, b in col))

    def upper(self, v):
        check(len(v) == len(self.mid), "dimension")
        check(
            sum(abs(x) * y for x, y in zip(v, self.mag)) < self.offset, "pack overflow"
        )
        q = self.bias + sum(x * y for x, y in zip(v, self.mid))
        # Lexicographic maximum of fixed-length big-endian byte strings.
        raw = q.to_bytes(self.width * self.m, "big")
        m = int.from_bytes(max(struct.iter_unpack(">32s", raw))[0], "big") - self.offset
        err = sum(max(0, x) * y for x, y in zip(v, self.err))
        return ceil(m + err, S)


@functools.lru_cache(maxsize=32)
def matrices(n, M):
    check(5 <= n < M // 2 and M % 2 == 0, "bad Fourier sizes")
    tt = [(S, S)] + [tap(j, M - n - 1) for j in range(1, n + 1)]
    check(all(0 < x <= y for x, y in tt), "invalid tap")
    data = [unit(j, M) for j in range(M)]
    P = Grid(
        [
            [(data[j * k % M][r] - 2, data[j * k % M][r] + 2) for k in range(M)]
            for r in range(2)
            for j in range(1, n + 1)
        ]
    )
    Q = []
    for j in range(3, n + 1):
        col = []
        for k in range(M // 2 + 1):
            # p_2m = m + sum_{v=2,4,...,2m-2} (2m-v) cos(vx)
            # p_{2m+1} = sum_{v=1,3,...,2m-1} (2m+1-v) cos(vx).
            lo = h = (j // 2) * S if j % 2 == 0 else 0
            for v in range(1 if j % 2 else 2, j, 2):
                t = data[v * k % M][0]
                u, w = divbox(t - 2, t + 2, *tt[v])
                lo += (j - v) * u
                h += (j - v) * w
            col.append((lo, h))
        Q.append(col)
    return tt, P, Grid(Q)


def angular(a, b, lo, h, T):
    """Lower bound for (a cos + b sin)*S on the given arc of turns."""
    cl, sl = unit(lo, T)
    ch, sh = unit(h, T)
    tol = 2 * (abs(a) + abs(b))
    u = min(a * cl + b * sl, a * ch + b * sh) - tol
    if h == lo:
        return u
    # Interior minimum only if (-a,-b) belongs to this arc.
    x = a * sl - b * cl >= -tol
    y = b * ch - a * sh >= -tol
    if (x and y) if 2 * (h - lo) <= T else (x or y):
        return min(u, -isqrt((a * a + b * b) * S * S) - 1)
    return u


class Block:
    def __init__(self, n, M, k, c, t0, t1, wm):
        check(
            3 <= k <= n and 0 < c < 500000000 and 0 <= t0 < t1 <= 1000000, "bad block"
        )
        self.n = n
        self.k = k
        self.tt, self.P, self.Q = matrices(n, M)
        self.T = T = (1 << 36) * k
        self.arcs = [(0, T)] * (n + 1)
        self.arcs[1] = (0, T // (2 * k))
        self.arcs[k] = (0, 0)
        self.leaves = 0
        self.weak = None
        c = c * (S // 10**9)
        R = S - 2 * c
        bl = [0]
        bh = [0]
        for j in range(1, n + 1):
            u, v = sinc(j)
            bl.append(2 * c * u // S)
            bh.append(ceil(2 * c * v, S))
        H = R + bh[2]
        check(H > 0, "nonpositive radius")
        min_t = max(
            [0] + [bl[1] - bh[j] - (j * j // 4) * H for j in range(3, n + 1, 2)]
        )
        x = isqrt(S * min_t)
        y = isqrt(S * (bh[1] + R)) + 1
        self.domain = (x, y)
        self.t0 = lo = max(t0 * (S // 10**6), x)
        self.t1 = h = min(t1 * (S // 10**6), y)
        check(lo <= h, "empty block")
        self.H = H
        self.Hlow = R + bl[2]
        self.q, self.start, self.stop, self.mix, *lm = wm
        check(
            4 <= self.q <= n
            and not self.q % 2
            and 0 <= self.start < self.stop
            and len(lm) == 2 * (n - 2)
            and 0 <= self.mix <= 10**6,
            "bad power band",
        )
        self.w0 = self.start * (S // 10**9)
        self.w1 = self.stop * (S // 10**9)
        self.wmax = (self.q * self.q // 4) * H

        def penalty(j, sign, lam):
            # Bound sign * integral p_j dsigma given w0 <= integral p_q dsigma <= w1.
            a = lam * S // (1 << 36)
            v = [0] * (n - 2)
            v[j - 3] = sign * S
            v[self.q - 3] -= a
            return ceil(
                max(0, self.Q.upper(v)) * H + a * (self.w1 if a >= 0 else self.w0), S
            )

        self.hl = isqrt(S * H) + 1
        self.params = []
        for j in range(3, n + 1):
            a = bl[j]
            b = bh[j]
            if j % 2:
                p = a - bh[1]
                q = b - bl[1]
                upper = min(b + R, q + ceil(h * h, S) + (j * j // 4) * H)
                lower = p + (lo * lo) // S - (j * j // 4) * H
            else:
                p = a + R
                q = b + R
                upper = q
                lower = p - (j * j // 4) * H
            plus = penalty(j, 1, lm[2 * (j - 3)])
            minus = penalty(j, -1, lm[2 * (j - 3) + 1])
            lower = max(lower, p + ((lo * lo) // S if j % 2 else 0) - plus)
            upper = min(upper, q + (ceil(h * h, S) if j % 2 else 0) + minus)
            L = isqrt(max(0, lower) * S)
            U = isqrt(max(0, upper) * S) + 1
            self.params.append((j, p, q, L, U))

    def verify_leaf(self, lam, v):
        n = self.n
        check(len(v) == 2 * n, "malformed separator")
        rhs = S * self.P.upper(v)
        m = [0]
        for j in range(1, n + 1):
            x = angular(v[j - 1], v[n + j - 1], *self.arcs[j], self.T)
            # The positive taper multiplies the true Fourier coefficient.
            m.append(x * self.tt[j][int(x < 0)] // S)
        al = []
        at = 0
        constant = 0
        for j, p, q, lo, h in self.params:
            # m[j] r >= a r^2 + beta. The slope can be chosen freely.
            denom = (
                lo + h
                if m[j] >= 0
                else max(1, 2 * (lo * (10**6 - self.mix) + h * self.mix) // 10**6)
            )
            a = m[j] * S // denom
            constant += quad(-a, m[j], lo, h) + a * (p if a >= 0 else q) // S
            al.append(a)
            if j % 2:
                at += a
        # lam = round(2^48 lambda). The separator components carry a
        # factor 2^32, so use 2^(-16) lam to match them. Any slope works.
        lam = lam * S // (1 << 16)
        al[self.q - 3] -= lam
        G = self.Q.upper(al)
        bound = constant + quad(at, m[1], self.t0, self.t1) + quad(G, m[2], 0, self.hl)
        bound -= ceil(
            G * (self.H if G >= 0 else self.Hlow)
            + lam * (self.w1 if lam >= 0 else self.w0),
            S,
        )
        gap = bound - rhs
        self.leaves += 1
        if self.weak is None or gap < self.weak:
            self.weak = gap
        check(gap > 0, f"leaf {self.leaves}, gap {gap}/{S}")

    def walk(self, f, depth=0):
        check(depth <= 200, "depth limit")
        a = next(f).split()
        if a[0] == b"L":
            self.verify_leaf(int(a[1]), list(map(int, a[2:])))
            return
        check(a[0] == b"S" and len(a) in (5, 6), "malformed node")
        j, *pts = map(int, a[1:])
        check(1 <= j <= self.n, "bad index")
        lo, h = self.arcs[j]
        if h - lo == self.T:
            check(pts[-1] - pts[0] == self.T, "incomplete circle")
        else:
            check(pts[0] == lo and pts[-1] == h, "gap at branch endpoint")
        for x, y in zip(pts, pts[1:]):
            check(x < y, "bad subarc")
            self.arcs[j] = (x, y)
            self.walk(f, depth + 1)
        self.arcs[j] = (lo, h)


def run(files):
    tic = time.monotonic()
    target = None
    total = 0
    rects = []
    for name in files:
        with lzma.open(name, "rb") if name.endswith(".xz") else open(name, "rb") as f:
            for head in f:
                a = head.split()
                check(len(a) == 7 and a[0] == b"B", "bad header")
                n, M, k, c, t0, t1 = map(int, a[1:])
                w = next(f).split()
                check(w[0] == b"W", "missing power band")
                b = Block(n, M, k, c, t0, t1, list(map(int, w[1:])))
                check(c == 410420000, "unexpected target")
                if target is None:
                    target = (c, b.q)
                check((c, b.q) == target, "inconsistent target")
                rects.append((b.t0, b.t1, b.w0, b.w1))
                b.walk(f)
                check(next(f).strip() == b"E", "bad footer")
                total += b.leaves
                print(
                    f"[{t0},{t1}] [{b.start},{b.stop}] {b.leaves} leaves, minimum integer gap {b.weak}, {time.monotonic() - tic:.2f} s",
                    flush=True,
                )
    check(total > 0, "empty proof")
    lo, hi = b.domain
    endpoints = sorted({lo, hi} | {x for row in rects for x in row[:2] if lo < x < hi})
    for lo, h in zip(endpoints, endpoints[1:]):
        stop = 0
        for u, v in sorted((u, v) for a, b0, u, v in rects if a <= lo and h <= b0):
            if u > stop:
                break
            stop = max(stop, v)
        check(stop >= b.wmax, f"gap at t={lo}/{S}, w={stop}/{S}")
    print(f"PASS: C1c < {target[0]}/1000000000, {total} leaves")


if __name__ == "__main__":
    run(sys.argv[1:])
