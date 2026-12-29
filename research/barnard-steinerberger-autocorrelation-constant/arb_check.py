#!/usr/bin/env python3
"""Second derivation of the circular moment certificate with Arb ball arithmetic.
Requires python-flint. Does not call the primary verifier or floating search."""

from flint import ctx, arb as A, arb_mat as Mat
from functools import lru_cache, reduce
from itertools import pairwise
import lzma
import time
import argparse
from concurrent.futures import ProcessPoolExecutor
from io import BytesIO

from functools import partial

ctx.prec = 130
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
def constants(n, m, single):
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
    if single:
        h = [[ZERO] * (m // 2 + 1), [ONE] * (m // 2 + 1)]
        diff = h[1]
        for j in range(2, n + 1):
            diff = [x + 2 * y for x, y in zip(diff, C[j - 1])]
            h.append([a + b for a, b in zip(h[j - 1], diff)])
        return tau, trig, Mat(h[2:])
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
    hull = band[0] == b"A"
    require(
        (hull and len(band) == n + 6)
        or (band[0] == b"W" and len(band) == 5 + 2 * (n - 2))
    )
    q, lw, hw, wt, *choices = map(int, band[1:])
    require(
        (4 <= q <= n or 10 <= -q <= n)
        and q % 2 == 0
        and 0 <= lw < hw
        and 0 <= wt <= 10**6
    )
    wlo = A(lw) / 10**9
    whi = A(hw) / 10**9
    weight = A(wt) / 10**6

    tau, PM, RM = constants(n, m, hull)
    freqs = [q] if q > 0 else list(range(10, -q + 1, 2))
    peakw = D * sum(j * j // 4 for j in freqs) / len(freqs)
    wgrid = [
        sum(RM[v - 3 + hull, i] for v in freqs) / len(freqs) for i in range(m // 2 + 1)
    ]

    def support(f, scale):
        return f * (whi if f >= 0 else wlo) + scale

    def aux(j, sgn, c):
        mult = A(c) / (2**36)
        peak = max_ball(
            [ZERO] + [sgn * RM[j - 3, k] - mult * wgrid[k] for k in range(m // 2 + 1)]
        )
        return support(mult, D * peak)

    if hull:
        scale, shift, *radii = choices
        require(scale >= 0 and shift >= 0)
        beta = A(scale) / 10**6
        g = A(shift) / 10**6
        require(radii.pop(0) == 0)
        dtop = R + base[1] - lo * lo
        dlower = ZERO.max(R + base[1] - u * u)
        require(dtop > 0)
        poly = {}
        for j in range(3, n + 1):
            count, *row = map(int, next(stream).split())
            require(2 <= count and len(row) == count + 5 * (count - 1))
            points = [A(x) / 10**7 for x in row[:count]]
            require(row[0] == 0 and points[-1] ** 2 >= base[j] + R)
            poly[j] = []
            slopes = iter(row[count:])
            for a, b in pairwise(points):
                require(a < b)
                weights = [A(next(slopes)) / 10**10 for _ in range(5)]
                require(min(weights) >= 0)
                poly[j].append((a * b, 1 / (a + b), weights))
        col = []
        for i, W in enumerate([*wgrid, None]):
            if W is None:
                X = Z = Y = ZERO
            else:
                u2 = RM[0, i]
                denom = W + beta * u2 + g
                require(denom > 0)
                X = (whi + beta * D + g * (R + base[1] - lo * lo)) / denom
                Z = W * X
                Y = X * u2
            auxvals = [
                ONE - Z / whi,
                (Z - wlo) / whi,
                ONE - Y / D,
                ONE - X / dtop,
                (X - dlower) / dtop,
            ]
            plus = []
            minus = []
            for j in range(3, n + 1):
                y = base[j] + R
                if W is not None:
                    y -= X * RM[j - 2, i]
                r = A(radii[j - 3]) / 10**9
                require(r > 0)
                value = (y / r + r) / 2
                for ab, tau0, co in poly[j]:
                    value = value.min(
                        (y + ab) * tau0 - sum(s * g for s, g in zip(co, auxvals))
                    )
                plus.append(value)
                minus.append((y / r + r) / 2)
            col.append([*plus, *minus, Z, Y, X])
        vertices = Mat(col).transpose()
    bounds = []
    for j in () if hull else range(3, n + 1):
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
    # Store angle intervals and modulus intervals on the same depth-first stack.
    root.extend([(0, 10**9)] * (n - 2))
    todo = [root]
    leaves = 0
    least = None
    group = []

    def replay(batch):
        nonlocal least
        p = Mat([row[0] for row in batch]) * PM
        if hull:
            values = Mat([row[1] for row in batch]) * vertices
            for row, peaks, rad in zip(batch, p.tolist(), values.tolist()):
                _, _, zeta, mag2, correction = row
                floor = -max_ball([-x for x in rad])
                diff = (
                    floor
                    - zeta * D
                    + parabola(zeta, mag2, ZERO, J)
                    - correction
                    - max_ball(peaks)
                )
                require(diff > 0)
                diff /= 2**10  # Hull vectors have ten more scaling bits.
                least = diff if least is None else least.min(diff)
            return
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
        if line[0] == b"R":
            j, *x = map(int, line[1:])
            require(hull and 3 <= j <= n and len(x) in (3, 4))
            require((x[0], x[-1]) == arcs[n + j - 2])
            for L, U in reversed(list(pairwise(x))):
                require(L < U)
                child = arcs.copy()
                child[n + j - 2] = (L, U)
                todo.append(child)
            continue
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
        require(
            (line[0] == b"L" or (line[0] == b"D" and hull))
            and len(line) == 2 * n + 2 + 2 * hull
        )
        leaves += 1
        mult = A(int(line[1])) / (2**16)
        v = list(map(int, line[2 + 2 * hull :]))
        wgt = [on_arc(v[i], v[i + n], *arcs[i + 1], T) * tau[i + 1] for i in range(n)]
        if hull:
            zeta = A(int(line[2])) / 256
            nu = A(int(line[3])) / 16
            mags = wgt[2:]
            gain = ZERO
            if line[0] == b"D":
                coef = list(map(int, next(stream).split()))
                require(len(coef) == 2 * (n - 2))
                lin = []
                quad = []
                for j, y in enumerate(mags, 3):
                    v1, v2 = coef[2 * j - 6 : 2 * j - 4]
                    require(v1 <= 0)
                    d = -v1 * tau[j]
                    z = -v2 * tau[j]
                    lin.append(d)
                    quad.append(z)
                    lo_j, hi_j = (A(y0) / 10**9 for y0 in arcs[n + j - 2])
                    a_j = A(radii[j - 3]) / 10**9
                    gain += parabola(-z / (2 * a_j), y - d, lo_j, hi_j) - z * a_j / 2
                factors = lin + quad + [mult, zeta, nu]
            else:
                factors = (
                    [f.max(ZERO) for f in mags]
                    + [f.min(ZERO) for f in mags]
                    + [mult, zeta, nu]
                )
            group.append(
                (
                    v,
                    factors,
                    zeta,
                    wgt[1],
                    support(mult, 0)
                    + nu * (R + base[1])
                    - parabola(nu, wgt[0], lo, u)
                    - gain,
                )
            )
            if len(group) >= 32:
                replay(group)
                group = []
            continue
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
        for j in freqs:
            alpha[j - 3] -= mult / len(freqs)
        const -= support(mult, 0)
        group.append((v, alpha, wgt[0], wgt[1], sum(alpha[::2]), const))
        if len(group) >= 64:
            replay(group)
            group = []
    if group:
        replay(group)
    require(next(stream).strip() == b"E" and leaves > 0)
    return tmin, tmax, leaves, least, q, lw, hw, peakw


def parse_files(files):
    for name in files:
        with (
            lzma.open(name, "rb") if name.endswith(".xz") else open(name, "rb")
        ) as stream:
            for head in stream:
                require(head.split()[0] == b"B")
                buf = BytesIO()
                for row in stream:
                    buf.write(row)
                    if row.strip() == b"E":
                        break
                else:
                    raise ValueError("unfinished block")
                yield tuple(map(int, head.split()[1:])), buf.getvalue()


def worker(job, *, target):
    header, data = job
    n, m, k, c, lo, hi = header
    require(c == target and 0 <= lo < hi <= 10**6)
    stream = BytesIO(data)
    a, b, leaves, lower, q, lw, hw, cap = check_block(stream, header)
    require(not stream.read())
    # Check that every possible t, by the fifth harmonic alone or
    # a higher one, lies in the same fixed interval for all blocks.
    require(a * 10**6 >= 580000 and b * 10**6 <= 682000)
    return (
        lo,
        hi,
        lw,
        hw,
        q,
        int((cap * 10**9).upper().ceil().unique_fmpz()),
        leaves,
        str(lower / 2**32),
    )


def combine(items, target):
    when = time.monotonic()
    count = 0
    rects = []
    for lo, hi, lw, hw, q, cap, leaves, gap in items:
        rects.append((lo, hi, lw, hw, q, cap))
        count += leaves
        print(
            lo,
            hi,
            lw,
            hw,
            leaves,
            "min",
            gap,
            "s",
            round(time.monotonic() - when, 1),
            flush=True,
        )
    require(count > 0)
    # For each choice of moment, compute all intervals with full vertical coverage.
    full = []
    for q in set(v for x, y, z, t, v, f in rects):
        cuts = sorted(set(x for r in rects if r[4] == q for x in r[:2]))
        top = max([r[5] for r in rects if r[4] == q])
        for lo, hi in pairwise(cuts):
            cap = 0
            for lw, hw in sorted(
                (z, t) for x, y, z, t, v, f in rects if x <= lo and hi <= y and v == q
            ):
                if lw <= cap:
                    cap = max(hw, cap)
            if cap >= top:
                full.append((lo, hi))
    pos = 682000
    for start, end in sorted(full, reverse=True):
        if pos <= end:
            pos = min(pos, start)
    require(pos <= 580000)
    print("PASS", target, "/ 10^9,", count, "independent Arb checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=1)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--strong", action="store_true", help="require the 0.410395 bound"
    )
    mode.add_argument(
        "--tight",
        action="store_true",
        help="require the 0.410400 bound instead of 0.410420",
    )
    parser.add_argument("files", nargs="+")
    opts = parser.parse_args()
    height = 410395000 if opts.strong else 410400000 if opts.tight else 410420000
    task = partial(worker, target=height)
    report = partial(combine, target=height)
    if opts.jobs == 1:
        report(map(task, parse_files(opts.files)))
    else:
        with ProcessPoolExecutor(max_workers=opts.jobs) as executor:
            report(
                executor.map(
                    task, sorted(parse_files(opts.files), key=lambda p: -len(p[1]))
                )
            )
