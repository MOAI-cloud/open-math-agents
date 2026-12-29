# A strict lower bound in Lean

[Lower.lean](Lower.lean) gives an independent proof of
$$
 \boxed{0.410378195722515456 < C_{1c}.}
$$
This is a one-sided bound. The proof uses a single rational spline. It requires neither the analytic construction of the candidate nor the global comparison. The data are 90 triples of integers and four scale parameters, all in the file. The optional [100-place calculation](Hundred.lean) below gives a much sharper bound by the same method.

## Why an atom gives a bound for functions

Write $D(\mu)$ for the distribution of $X-Y$ for independent $X,Y$ of law $\mu$. If $D(\mu)\ge c\,1_{[-1,1]}\,dt$ for some probability measure on the line and $c\ge0$, integration of nonnegative trigonometric polynomials gives feasibility in every Fourier test. Thus $c\le \texttt{value}$ by `measure_le_value`. The theorems `series_eq` and `sharp_constant` of [Fourier.lean](Fourier.lean) identify this number with the least constant for the original inequality on functions.

For $K>0$ take the measure proportional to $K\delta_0+p(t)\,dt$, with $p$ nonnegative, measurable and integrable. The density of the unnormalized differences at a positive lag $t$ is at least
$$
 Kp(t)+R_p(t),\qquad R_p(t)=\int p(x)p(x+t)\,dx .
$$
A lower bound $T\ge0$ on this expression for $0\le t<1$, with the products integrable, gives $T/(K+\int p)^2\le C_{1c}$ by `Witness.one_atom`. The two endpoints have zero Lebesgue measure. The Fourier theorem handles the passage back to the minimum over a closed interval.

## A finite criterion for all lags

Let $H_i(y)=1_{y>0}y^i/i!$ and $m$ be a positive integer. An entry $(a,i,c)$ contributes $cH_i(a-mt)$ to $p(t)$. A polynomial identity checked in the calculation gives the alternative sum with terms
$$
 (-1)^{i+1}c\,1_{mt\ge a}\,\frac{(mt-a)^i}{i!}.
$$
The complementary endpoint convention matters at degree zero. All knots lie in $[0,m]$, hence $p$ vanishes outside $[0,1]$.

Use the second representation for $p(x)$ and the first for $p(x+t)$. For $t\ge0$ the pair $(a,i,c),(b,j,d)$ contributes to $mR_p(t)$ precisely
$$
 (-1)^{i+1}cd\,H_{i+j+1}(b-a-mt).
$$
This is an integral of two powers over an interval, proved by induction using integration by parts. Pairs with $b\le a$ can be discarded. Adding $mKp$ leaves a spline of the same form.

Multiply the two splines $p$ and $m(Kp+R_p)$ by a common multiple $B$ of the required factorials. Sweep the knots in decreasing order, translating the current ordinary polynomial on each step. On an interval of width $w$, a lower bound for a polynomial in $0\le y\le w$ is obtained recursively from
$$
 F_w(0)=0,\qquad
 F_w(a+yq)=a+w\min(0,F_w(q)).
$$
The checker may also use this bound after reversing the interval. For the first spline it checks nonnegativity and that the final polynomial vanishes identically, giving the alternative representation. For the second it checks a lower bound $L$ through the entire range $0\le t<1$.

The mass calculation gives the integer $M=Bm\int p$. The last step of `Witness.check` tests
$$
 u(BmK+M)^2 < vLBm .
$$
The theorem `Witness.check_sound` proves that a successful check implies $u/v<C_{1c}$ for any input. In the example $m=235747$, the first knot is $37766$, the maximum degree is 16 and $B=33!$. Lean checks the concrete inequality by kernel reduction (`decide +kernel`). The resulting theorem is `BarnardSteinerberger.Witness.lower_bound`.

## A 100-place calculation

[Hundred.lean](Hundred.lean) proves $N/10^{100}<C_{1c}$, where $N$ is the following integer written in two lines of 50 digits each.

~~~text
41037819572251545662095970544342518574380502631128
90056497048678810129421334636306551746060449284830
~~~

This is a strict lower endpoint. The proof makes no claim that its 100 places match the decimal expansion of the optimum. The [branch calculation](local.md) uses other splines.

The certificate has 1,563 nonzero triples on 44 knots. The maximum degree is 54, and forming the height gives degree at most 109. The parameters for $p$ are
$$
 m=4555403228354666705384753,\qquad K=10^{112}m^{54}.
$$
The first knot is $729762662193465307340214$. To keep the numbers small, take $B$ to be the least common multiple of the integers from 1 to 109. In both sweeps and the mass formula multiply by the coefficient before dividing by the factorial. The checker verifies each division is exact.

Here are two ways the larger calculation saves work.

1. At knot $a$ form the polynomial $J_a(X)=\sum_i c_{a,i} X^i$ from the triples. The coefficients of the height at knot $r$ are those of
$$
 mKJ_r(X)-X\sum_{b-a=r}J_a(-X)J_b(X),
$$
where only $b>a$ is needed and the first term includes all original knots. Evaluate at $E=2^{9676}$ and multiply once per pair of knots. Recover a proposed coefficient list by centered division in base $E$, retaining the last quotient. If $S$ is the sum of absolute input coefficients and $S'$ the corresponding sum for the proposal, check
$$
 S(|mK|+S)+S'<E.
$$
This bounds the absolute difference at **each** knot and degree by less than $E$. Since the evaluations agree at each knot, the constant terms agree modulo $E$ and therefore agree as integers. Subtract and divide by $E$ to repeat the argument. This is Kronecker substitution with a verified uniqueness test.

2. To translate $v(X)=\sum a_i X^i$ by $w$, evaluate $v(D+w)$ and decode the result in base $D$ into $\sum b_i X^i$. Use it if
$$
 \sum_i |a_i|(1+|w|)^i+\sum_i |b_i|<D.
$$
The first sum bounds the sum of absolute coefficients after translation, so the same uniqueness argument applies. The implementation uses $D=2^{16}E(109!+1)$ and falls back on ordinary translation if needed. Pairing adjacent coefficients and splitting the digit range in halves reduce intermediate storage.

The last theorem is `BarnardSteinerberger.Witness.Packed.high_precision`. The supplied data and the arithmetic proof need no external programs. See [the reproduction instructions](README.md) for the Lean version and build commands.
