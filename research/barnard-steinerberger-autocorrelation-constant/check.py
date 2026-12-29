#!/usr/bin/env python3
"""Independent verifier for the circular moment upper bound. Only Python integers."""

import functools
from fractions import Fraction
from math import isqrt
import struct
import time
import lzma
from itertools import groupby
import argparse
from io import BytesIO
from concurrent.futures import ProcessPoolExecutor

from functools import partial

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
        self.width = 24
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
            raw = b"".join(
                (a + self.offset).to_bytes(self.width, "little") for a, b in col
            )
            self.mid.append(int.from_bytes(raw, "little") - self.bias)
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
        m = int.from_bytes(max(struct.iter_unpack(">24s", raw))[0], "big") - self.offset
        err = sum(max(0, x) * y for x, y in zip(v, self.err))
        return ceil(m + err, S)


@functools.lru_cache(maxsize=32)
def matrices(n, M, q, single):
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
    for j in range(2 if single else 3, n + 1):
        col = []
        for k in range(M // 2 + 1):
            # p_2m = m + sum_{v=2,4,...,2m-2} (2m-v) cos(vx)
            # p_{2m+1} = sum_{v=1,3,...,2m-1} (2m+1-v) cos(vx).
            lo = h = (j // 2) * S if j % 2 == 0 else 0
            if single:
                lo = h = j * S
            for v in range(1, j) if single else range(1 if j % 2 else 2, j, 2):
                t = data[v * k % M][0]
                u, w = divbox(t - 2, t + 2, *tt[v])
                lo += (j - v) * u * (2 if single else 1)
                h += (j - v) * w * (2 if single else 1)
            col.append((lo, h))
        Q.append(col)
    check((q in range(4, n + 1, 2)) or (-q in range(10, n + 1, 2)), "bad power")
    indices = [q] if q > 0 else list(range(10, -q + 1, 2))
    w = [
        (
            sum(a for a, b in vals) // len(indices),
            ceil(sum(b for a, b in vals), len(indices)),
        )
        for vals in zip(*(Q[j - 3 + single] for j in indices))
    ]
    return (
        tt,
        P,
        Grid(Q + [w]),
        Q,
        w,
        ceil(sum(j * j // 4 for j in indices) * S, len(indices)),
    )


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
    def __init__(self, n, M, k, c, t0, t1, wm, kind, stream=None):
        check(
            3 <= k <= n and 0 < c < 500000000 and 0 <= t0 < t1 <= 1000000, "bad block"
        )
        self.n = n
        self.k = k
        self.tt, self.P, self.Q, gs, ws, cap = matrices(n, M, wm[0], kind == b"A")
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
            4 <= abs(self.q) <= n
            and not self.q % 2
            and 0 <= self.start < self.stop
            and 0 <= self.mix <= 10**6,
            "bad power band",
        )
        self.w0 = self.start * (S // 10**9)
        self.w1 = self.stop * (S // 10**9)
        self.wmax = ceil(cap * H, S)
        self.hl = isqrt(S * H) + 1
        self.hull = kind == b"A"
        if self.hull:
            check(lm.pop(2) == 0, "bad marker")
            check(
                len(lm) == n and lm[0] >= 0 and lm[1] >= 0,
                "bad scale parameters",
            )
            beta, eta = (x * (S // 10**6) for x in lm[:2])
            self.bounds = [(0, S)] * (n + 1)
            self.rad = radii = [0] * 3 + [r * (S // 10**9) for r in lm[2:]]
            self.dh, self.dl = bh[1] + R, bl[1] + R
            dmax = self.dh - lo * lo // S
            check(dmax >= 0, "bad radius")
            # x_i >= (w1 + beta*H + eta*dmax)/(P_i + beta*g2_i + eta).
            xs = []
            ww = []
            zz = []
            for (p, q), (u, v) in zip(ws, gs[0]):
                den = p + beta * u // S + eta
                check(den > 0, "bad denominator")
                x = ceil(self.w1 * S + beta * H + eta * dmax, den)
                xs.append(x)
                ww.append((x * p // S, ceil(x * q, S)))
                zz.append((x * u // S, ceil(x * v, S)))
            xs.append(0)
            ww.append((0, 0))
            zz.append((0, 0))
            dmin = max(0, self.dl - ceil(self.t1 * self.t1, S))
            check(dmax > 0, "empty d range")
            discounts = []
            for x, (left, h), (r, s) in zip(xs, ww, zz):
                discounts.append(
                    [
                        ceil((self.w1 - left) * S, self.w1),
                        ceil((h - self.w0) * S, self.w1),
                        ceil((H - r) * S, H),
                        ceil((dmax - x) * S, dmax),
                        ceil((x - dmin) * S, dmax),
                    ]
                )
            plus = []
            minus = []
            for j in range(3, n + 1):
                rad = radii[j]
                check(rad > 0, "bad tangent")
                pos = []
                neg = []
                nc, *ns = map(int, next(stream).split())
                check(nc >= 2 and len(ns) == 6 * nc - 5, "invalid mesh")
                endpoints = [x * (S // 10**7) for x in ns[:nc]]
                weights = ns[nc:]
                check(
                    endpoints[0] == 0
                    and endpoints[-1] ** 2 >= (R + bh[j]) * S
                    and min(weights) >= 0,
                    "bad power mesh",
                )
                check(all(x < y for x, y in zip(endpoints, endpoints[1:])), "bad grid")
                planes = [
                    (x * y, x + y, *weights[5 * i : 5 * i + 5])
                    for i, (x, y) in enumerate(zip(endpoints, endpoints[1:]))
                ]
                for x, (left, h) in zip(xs, gs[j - 2] + [(0, 0)]):
                    a = bl[j] + R - ceil(x * h, S)
                    b = bh[j] + R - x * left // S
                    z = ceil(b * S + rad * rad, 2 * rad)
                    f = t0 = (a * S + rad * rad) // (2 * rad)
                    f1, f2, f3, f4, f5 = discounts[len(pos)]
                    for uv, den, w1, w2, w3, w4, w5 in planes:
                        q = (a * S + uv) // den - ceil(
                            w1 * f1 + w2 * f2 + w3 * f3 + w4 * f4 + w5 * f5, 10**10
                        )
                        f = min(f, q)
                    pos.append((f, f))
                    neg.append((t0, z))
                plus.append(pos)
                minus.append(neg)
            self.vertices = Grid(plus + minus + [ww, zz, [(x, x) for x in xs]])
            return
        check(len(lm) == 2 * (n - 2) and kind == b"W", "wrong number of slopes")

        def penalty(j, sign, lam):
            # Bound sign * integral p_j dsigma given w0 <= integral p_q dsigma <= w1.
            a = lam * S // (1 << 36)
            v = [0] * (n - 1)
            v[j - 3] = sign * S
            v[-1] -= a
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

    def verify_leaf(self, lam, v, weights=None):
        n = self.n
        if self.hull:
            ze = v.pop(0) * S // (1 << 8)
            nu = v.pop(0) * S // 16
        check(len(v) == 2 * n, "malformed separator")
        rhs = S * self.P.upper(v)
        m = [0]
        for j in range(1, n + 1):
            x = angular(v[j - 1], v[n + j - 1], *self.arcs[j], self.T)
            # The positive taper multiplies the true Fourier coefficient.
            m.append(x * self.tt[j][int(x < 0)] // S)
        if self.hull:
            lam = lam * S // (1 << 16)
            gain = 0
            if weights is None:
                ll = [-max(0, x) for x in m[3:]]
                uu = [-min(0, x) for x in m[3:]]
            else:
                check(len(weights) == 2 * (n - 2), "malformed power correction")
                ll, uu = [], []
                for j, a, b in zip(range(3, n + 1), weights[::2], weights[1::2]):
                    check(a <= 0, "positive lower multiplier")
                    z = self.rad[j]
                    x = a * self.tt[j][0]
                    y = b * self.tt[j][0]
                    ll.append(x)
                    uu.append(y)
                    gain += quad(
                        y * S // (2 * z), m[j] + x, *self.bounds[j]
                    ) + y * z // (2 * S)
            v = ll + uu + [-lam, -ze, -nu]
            bound = gain + quad(ze, m[2], 0, self.hl) - self.vertices.upper(v)
            bound -= ceil(ze * (self.H if ze >= 0 else self.Hlow), S)
            bound += quad(nu, m[1], self.t0, self.t1) - ceil(
                nu * (self.dh if nu >= 0 else self.dl), S
            )
            bound -= ceil(lam * (self.w1 if lam >= 0 else self.w0), S)
        else:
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
            al.append(-lam)
            G = self.Q.upper(al)
            bound = (
                constant + quad(at, m[1], self.t0, self.t1) + quad(G, m[2], 0, self.hl)
            )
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
        check(depth <= 400, "depth limit")
        a = next(f).split()
        if a[0] == b"R":
            check(self.hull and len(a) in (5, 6), "bad power split")
            j, *p = map(int, a[1:])
            check(3 <= j <= self.n, "bad power index")
            pts = [x * (S // 10**9) for x in p]
            lo, h = self.bounds[j]
            check(pts[0] == lo and pts[-1] == h, "power gap")
            for x, y in zip(pts, pts[1:]):
                check(x < y, "bad power subinterval")
                self.bounds[j] = (x, y)
                self.walk(f, depth + 1)
            self.bounds[j] = (lo, h)
            return
        if a[0] == b"D":
            check(self.hull, "invalid type D leaf")
            self.verify_leaf(
                int(a[1]), list(map(int, a[2:])), list(map(int, next(f).split()))
            )
            return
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


def blocks(files):
    for name in files:
        reader = lzma.open if name.endswith(".xz") else open
        with reader(name, "rb") as f:
            for head in f:
                rows = [head]
                for line in f:
                    rows.append(line)
                    if line.strip() == b"E":
                        break
                check(rows[-1].strip() == b"E", "missing footer")
                yield b"".join(rows)


def replay(data, *, target):
    f = BytesIO(data)
    a = next(f).split()
    check(len(a) == 7 and a[0] == b"B", "bad header")
    n, M, k, c, t0, t1 = map(int, a[1:])
    check(c == target, "unexpected target")
    w = next(f).split()
    check(w[0] in (b"W", b"A"), "unknown block type")
    b = Block(n, M, k, c, t0, t1, list(map(int, w[1:])), w[0], f)
    b.walk(f)
    check(next(f).strip() == b"E" and not f.read(), "bad footer")
    rect = (b.t0, b.t1, b.w0, b.w1, b.q, b.wmax)
    return rect, b.domain, b.leaves, b.weak, (t0, t1, b.start, b.stop)


def verify(results, target):
    tic = time.monotonic()
    total = 0
    rects = []
    lo, hi = 0, S
    for rect, domain, leaves, gap, block in results:
        rects.append(rect)
        total += leaves
        # The largest bandwidth in the proof imposes all these necessary bounds.
        lo, hi = max(lo, domain[0]), min(hi, domain[1])
        print(
            *block,
            leaves,
            "leaves, minimum integer gap",
            gap,
            "seconds",
            round(time.monotonic() - tic, 2),
            flush=True,
        )
    check(total > 0 and lo < hi, "empty proof")
    endpoints = sorted({lo, hi} | {x for row in rects for x in row[:2] if lo < x < hi})
    for lo, h in zip(endpoints, endpoints[1:]):
        bands = sorted(
            (q, m, u, v) for a, b0, u, v, q, m in rects if a <= lo and h <= b0
        )
        covered = False
        for (qq, cap), rows in groupby(bands, key=lambda row: row[:2]):
            stop = 0
            for _, _, u, v in rows:
                if u > stop:
                    break
                stop = max(stop, v)
            covered |= stop >= cap
        check(covered, f"gap at t={lo}/{S}")
    print(f"PASS: C1c < {target}/1000000000, {total} leaves")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("-j", "--jobs", type=int, default=1)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument(
        "--strong", action="store_true", help="require the 0.410395 bound"
    )
    mode.add_argument(
        "--tight",
        action="store_true",
        help="require the 0.410400 bound instead of 0.410420",
    )
    cli.add_argument("files", nargs="+")
    args = cli.parse_args()
    height = 410395000 if args.strong else 410400000 if args.tight else 410420000
    task = partial(replay, target=height)
    report = partial(verify, target=height)
    if args.jobs == 1:
        report(map(task, blocks(args.files)))
    else:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            report(pool.map(task, sorted(blocks(args.files), key=len, reverse=True)))
