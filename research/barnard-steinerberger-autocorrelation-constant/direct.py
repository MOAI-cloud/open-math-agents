"""Independent ball-arithmetic certificate for the lower bound alone.

Requires python-flint. The rational spline here uses unrounded interior jumps.
Only S, T and the primal list in jumps.json are used.
"""

from pathlib import Path
from math import factorial
from itertools import pairwise
import json
from flint import arb, arb_poly, ctx


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def reconstruct(scale, s, t, p):
    # Derivative jumps on the integer lattice, exact rational recurrence
    # interpreted in real balls. Terms of order k only use orders < k.
    coeff = [{scale: -t, s: arb(p[0]) / scale}]
    for k, item in enumerate(p[1:], 1):
        layer = {s: arb(item) / scale}
        for j in range(k):
            for y, b in coeff[j].items():
                factor = -b if j % 2 else b
                for x, a in coeff[k - 1 - j].items():
                    if x > y + s:
                        layer[x - y] = layer.get(x - y, 0) + factor * a
        coeff.append(layer)
    knots = sorted(set().union(*coeff))
    return {x: arb_poly([layer.get(x, 0) for layer in coeff]) for x in knots}


def verify(source):
    ctx.prec = 640
    scale, s, t0, p, _ = json.loads(source.read_text(encoding="ascii"))
    for v in [scale, s, t0, *p]:
        require(type(v) is int, "integer inputs")
    t = arb(t0) / scale
    r = arb(s) / scale
    n = len(p)
    require(
        0 < s < scale and r < arb("0.17") and t > arb("2.54") and n >= 2, "parameters"
    )
    J = reconstruct(scale, s, t, p)
    print("PASS  derivative recurrence at", len(J), "knots", flush=True)
    fac = [arb(factorial(i)) for i in range(2 * n + 1)]
    inv = [1 / x for x in fac]
    neg = {
        x: arb_poly([(-c if i % 2 else c) for i, c in enumerate(js.coeffs())])
        for x, js in J.items()
    }
    # In the residual, orders < n cancel by construction.
    # Enclose every pair separately at its maximum possible distance.
    tail = arb(0)
    for x, f in J.items():
        for y, g in neg.items():
            if x <= y + s:
                continue
            u = arb(x - y - s) / scale
            h = (f * g).right_shift(n - 1)
            tail += u**n * arb_poly(
                [abs(v) * inv[k + n] for k, v in enumerate(h.coeffs())]
            )(u)
    eps = arb(1) / 10**104
    require(tail < eps / 4, "truncation")
    # Descend through the intervals to get the right expansion in the
    # physical coordinate. Convert it and its derivative to Bernstein form.
    q = arb_poly()
    mass = arb(0)
    knots = sorted(J, reverse=True)
    coords = {x: arb(x) / scale for x in knots}

    def contribution(x):
        a = arb_poly([c * inv[i] for i, c in enumerate(J[x].coeffs())])
        return a(arb_poly([-coords[x], 1]))

    def bern(a, d):
        # b_j = (j!/d!) * sum_{i<=j} a_i (d-i)! / (j-i)!
        b = arb_poly([a[i] * fac[d - i] for i in range(d + 1)]) * arb_poly(inv[: d + 1])
        return [b[j] * fac[j] * inv[d] for j in range(d + 1)]

    for right, left in pairwise(knots):
        q -= contribution(right)
        h = coords[right] - coords[left]
        z = arb_poly([coords[left], h])
        vals = bern(q(z), n - 1)
        slopes = bern(q.derivative()(z), n - 2)
        require(all(v > -eps and v < arb("2.56") for v in vals), "spline range")
        require(all(v > arb("-0.05") for v in slopes), "spline slopes")
        mass += h * sum(vals) / n
    require(abs(q(r)) < eps, "onset")
    # q minus the last left expansion is the global polynomial mismatch.
    mismatch = sum(abs(v) for v in (q - contribution(s)).coeffs())
    require(tail + 3 * mismatch < eps, "full residual")
    print("PASS  all Bernstein coefficients, residual and endpoint")
    numerator = int(
        "4103781957225154566209597054434251857438050263112890056497048678810129421334636306551746060449284830"
    )
    require(mass > 1 and mass < 2, "mass")
    require(
        (t - 3 * eps) * 10**100 > numerator * (1 + mass + eps) ** 2,
        "strict lower bound",
    )
    print("PASS  C1c > 0." + str(numerator))


if __name__ == "__main__":
    verify(Path(__file__).with_name("jumps.json"))
