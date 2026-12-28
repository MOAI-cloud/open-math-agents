# Numerical certificates for the autocorrelation constant

The exact formulas and the connection with the original inequality are in the [main note](README.md). Here we prove

$$
\frac{4103781}{10^7}<C_{1c}<\frac{410420}{10^6}.
$$

The upper calculation rules out a solution of a **single** Fourier test, $U(279631/100000,64)$, at the stated height. Different parts of the certificate may use fewer frequencies, since restricting a positive semidefinite matrix to a principal block preserves positivity.

## Lower bound

[lower.py](lower.py) specifies a nonnegative function $p$ in Bernstein form on $[4,17]$, $[17,21]$ and $[21,25]$, zero elsewhere. The listed coefficients have common denominator $10^8$. Place a unit atom at zero and give the rest of the measure density $p(25x)$. Its mass, computed by averaging each piece's Bernstein coefficients and multiplying by its length in $x$, is

$$
P=49815880747/20000000000 .
$$

Away from zero the difference measure has density, at positive lag $u/25$,

$$
H(u)=p(u)+\frac1{25}\int p(v)p(v+u)\,dv .
$$

The code expands $p(u)=\sum J_{r,j}(u-r)_+^j$ using jumps in the Taylor coefficients at each knot. Coefficients at either end of a degree-$d$ piece on $[a,b]$ are $\binom{d}{j}/(b-a)^j$ times the first or last $j$th forward difference of its Bernstein coefficients. Use right minus left at each knot. Values at a knot have no effect on the measure.

For the reflection $p(-u)$ the terms become $-(-1)^j J_{r,j}(u+r)_+^j$. The discarded polynomial is identically zero because the expansion of $p$ vanishes beyond its support. Convolving two truncated powers of degrees $j,k$ gives a truncated power at the sum of the knots, of degree $j+k+1$ and coefficient $j!k!/(j+k+1)!$. This follows by integration on the overlap.

The check subtracts $4103781 P^2/10^7$ from $H$ and uses the knots $0,4,8,13,17,21,25$. For a polynomial $\sum a_i z^i$ on the unit interval the Bernstein coefficients of degree $D$ are

$$
\sum_{i\le j} a_i\binom ji/\binom Di,\qquad 0\le j\le D.
$$

After one subdivision the seven pieces all have strictly positive coefficients. The Bernstein basis is nonnegative and sums to one. The least coefficient therefore gives a uniform positive margin.

To pass to an $L^1$ function, divide the measure by $P$ and convolve with a nonnegative continuous probability density supported on $[-\eta,\eta]$. Its autocorrelation is the normalized difference measure convolved with the autocorrelation of this density, a probability kernel supported on $[-2\eta,2\eta]$. The margin survives on $[-1+2\eta,1-2\eta]$. Rescaling the lag interval to $[-1,1]$ multiplies the height by $1-2\eta$. For sufficiently small positive $\eta$ the result still strictly exceeds $4103781/10^7$.

## Upper bound

### The two measures

Use angular coordinates modulo $2\pi$. Let $c=0.410420$, $L=279631/100000$, $\xi=2\pi/L$, $b_j=2c\operatorname{sinc}(j\xi)$, $R=1-2c$ and $H=R+b_2$. Here $H$ is a scalar unrelated to the lower witness.

By the two moment tests, feasibility would give a probability measure $\mu$ and a nonnegative measure $\rho$ of mass $R$ with

$$
z_j=\int e^{ijx}\,d\mu(x),\qquad
r_j^2=|z_j|^2=b_j+\int\cos(jx)\,d\rho(x),\qquad 1\le j\le N .
$$

We take $N\le64$ in each block. Put $t=r_1$ and $h=r_2$. Rotate the probability measure to make $z_a$ real nonnegative, where the certificate uses $a=8$. A choice among the remaining $a$ rotations, followed if needed by reflection, puts the phase of $z_1$ in $[0,\pi/a]$. These choices also work for zero moments, whose phases can be chosen freely.

The second frequency is useful because $H$ is small. The measure

$$
d\sigma=(1-\cos 2x)\,d\rho
$$

has mass $H-h^2$. Introduce polynomials satisfying $(1-\cos2x)p_j(x)=\cos((j\bmod2)x)-\cos jx$. Explicitly,

$$
p_j(x)=
\begin{cases}
j/2+\displaystyle\sum_{2\le v<j,\ v\ \mathrm{even}}(j-v)\cos(vx) & j\ \mathrm{even},\\
\displaystyle\sum_{1\le v<j,\ v\ \mathrm{odd}}(j-v)\cos(vx) & j\ \mathrm{odd}.
\end{cases}
$$

The identity follows by multiplying out or using $p_j=2p_{j-2}-p_{j-4}+2\cos((j-2)x)$ with $p_0=p_1=0$, $p_2=1$ and $p_3=2\cos x$. Thus $|p_j|\le\lfloor j^2/4\rfloor$, with $p_j\ge0$ for even $j$. For $j\ge3$ write $\epsilon_j=j\bmod2$ and $A_j=b_j+R$ for even $j$, $A_j=b_j-b_1$ for odd $j$. Then

$$
r_j^2=A_j+\epsilon_j t^2-\int p_j\,d\sigma .
\tag{1}
$$

All $r_j^2\le R+b_j$. For odd $j\ge3$, (1) gives $t^2\ge b_1-b_j-\lfloor j^2/4\rfloor H$. The initial rectangle is therefore bounded by these constraints on $t$ and by

$$
0\le W=\int p_q\,d\sigma\le (q^2/4)H,\qquad q=24 .
$$

The checker verifies coverage of this rectangle by the closed blocks, with no gaps.

### Replacing a continuous maximum by a finite one

For an even grid size $M>2N$ put $m=M-N-1$, $\alpha=\pi/(m+2)$ and $v_i=\sin(i\alpha)$ for $1\le i\le m+1$. The degree-$m$ polynomial

$$
K(x)=\frac{|\sum_\ell v_\ell e^{i\ell x}|^2}{\sum_i v_i^2}
$$

is nonnegative with constant term one. Its Fourier coefficients for $1\le j\le N$ are positive and equal to

$$
s_j=\frac{\sum_i v_i v_{i+j}}{\sum_i v_i^2}
=\frac{(m+1-j)\cos(j\alpha)+\sin((j+1)\alpha)/\sin\alpha}{m+2},
$$

where out-of-range entries are zero. The last identity follows by summing cosines. For any nonnegative measure $\nu$, put nonnegative weights $M^{-1}\int K(x_k-y)\,d\nu(y)$ at $x_k=2\pi k/M$. Their total is $\nu(\mathbb T)$ and their first $N$ moments are $s_j\widehat\nu(j)$ with the positive-exponent convention. Indeed $m+N<M$, so averaging on this grid kills every nonconstant character that occurs in the product.

Consequently any real vector $d=(u_1,\ldots,u_N,v_1',\ldots,v_N')$ gives

$$
\sum_{j=1}^N s_j(u_j\Re z_j+v'_j\Im z_j)
\le P(d):=\max_k\sum_{j=1}^N(u_j\cos(jx_k)+v'_j\sin(jx_k)).
\tag{2}
$$

For a cosine polynomial $g$ of degree at most $N$, define $Q(g)$ to be the maximum on the same grid after dividing its nonconstant cosine coefficients by their respective $s_j$. The same identity gives $\int g\,d\sigma\le(H-h^2)Q(g)$. This justifies both finite maxima without assuming that either original measure is supported on the grid.

### A checkable inequality on a box of phases

For a block $t\in[t_0,t_1]$, $W\in[w_0,w_1]$, let $J(\lambda)=\max(\lambda w_0,\lambda w_1)$. For any real $\lambda$,

$$
\int g\,d\sigma
\le H\max(0,Q(g-\lambda p_q))+J(\lambda).
\tag{3}
$$

Apply (3) to $p_j$ and $-p_j$, using the two supplied multipliers per frequency. Combine with (1), $|\int p_j\,d\sigma|\le\lfloor j^2/4\rfloor H$ and $0\le r_j^2\le R+b_j$ to get intervals $l_j\le r_j\le u_j^*$.

The tree subdivides the phases into closed arcs $I_j$. For a proposed $d$ define

$$
m_j=s_j\min_{\theta\in I_j}(u_j\cos\theta+v'_j\sin\theta).
$$

The left side of (2) is at least $\sum m_j r_j$. For $j\ge3$ take any $a_j$ and set $\beta_j=\min_{l_j\le r\le u_j^*}(m_jr-a_jr^2)$. In the variable $r^2$, the chord of the square root is convenient when $m_j\ge0$ and a tangent is convenient when $m_j<0$. These choices affect the strength of the certificate. The inequality $m_jr_j\ge a_jr_j^2+\beta_j$ holds for every slope.

For one more multiplier $\lambda$, put

$$
G=Q\left(\sum_{j=3}^N a_j p_j-\lambda p_q\right),\qquad
T=\sum_{3\le j\le N,\ j\ \mathrm{odd}}a_j .
$$

Insert (1) into the quadratic bounds. Keeping the exact mass $H-h^2$ in the last application of the grid identity gives the necessary inequality

$$
\begin{aligned}
 P(d)\ \ge{}&\sum_{j=3}^N(\beta_j+a_j A_j)-GH-J(\lambda)\\
 &+\min_{t_0\le t\le t_1}(Tt^2+m_1t)
 +\min_{0\le h\le\sqrt H}(Gh^2+m_2h).
\end{aligned}
\tag{4}
$$

The checker proves the strict reverse of (4) at **every leaf**. The domain coverage and the finite maximum theorem in the main note now give $C_{1c}\le U(L,64)<c$.

## Computation and audit

[search.cpp](search.cpp) looks for separating vectors in floating point. It uses a revised simplex search with columns for angular arcs, the probability simplex in (2), and the radial bounds in (4). A gap between a convex combination of magnitudes and the magnitude of the corresponding combination suggests a phase to split. The angles of the lower example are used as subdivision hints. They can all be wrong without compromising verification. An unsuccessful search is inconclusive.

[run.py](run.py) builds the search for five choices of $N,M$, partitions the $t,W$ rectangle into 21 blocks and passes the resulting trees to [check.py](check.py). The column counts, choice of arcs and number of leaves can vary with the compiler and processor. The required height is fixed in the checkers. A successful reproduction requires a full `PASS`, including the final coverage check.

| Line | Interpretation |
| --- | --- |
| `B N M a c t0 t1` | Start a block. Heights use units $10^{-9}$ and $t$ endpoints use $10^{-6}$. |
| `W q w0 w1 mix ...` | $W$ endpoints use $10^{-9}$. The tangent point interpolates between the radius bounds with weight `mix` in millionths. The remaining $2(N-2)$ integers give the multipliers in (3) in units $2^{-36}$. |
| `S j x0 ... xr` | Subdivide phase $j$ at the listed endpoints in units of $1/(a2^{36})$ turns. Children occur in order, depth first. For a full circle the starting point is arbitrary. Otherwise the endpoints must agree exactly with the parent. |
| `L lambda ...` | Supply the multiplier for (4) in units $2^{-48}$ and the $2N$ components of $d$ in units $2^{-32}$, cosines first. |
| `E` | End a fully traversed block. |

The primary checker uses integer arithmetic throughout the comparisons. It brackets $\pi$ by Machin's identity with alternating series bounds and uses a degree-48 Taylor expansion after quadrant reduction. With internal scale $B=10^{32}$, argument reduction costs less than $2/B$. Rounding each term down in the recurrence costs less than $1/B$ per step, with cumulative propagation at most $e^2/B$ per step. The analytic remainder is bounded by $2^{49}/49!$. Together these are below $10^{-20}$. Conversion to the output scale $10^{20}$ thus needs at most two units of enclosure. For the minimum of a sinusoid it checks the endpoints and the antipodal direction to the coefficient vector whenever the arc could contain it.

To compute many grid dot products at once the checker packs one column into one integer with 256 bits per grid point. A bias of $2^{255}$ per slot and an explicit absolute-sum check prevent carries or borrows in the final representation. Missing interval widths are added in the direction that increases the upper bound. The two scalar quadratics are minimized at endpoints or at a stationary point. A gap of zero fails.

[arb_check.py](arb_check.py) is an optional second implementation using Arb ball arithmetic via `python-flint`. It computes the taper by direct sine products, uses the recurrence for $p_j$, rotates each arc onto its bisector and walks the partition with an explicit stack. It also checks coverage in the opposite coordinate order. To run both verifiers use

```sh
python3 -I run.py -j 4 --arb --keep certificate.tree
```

They can also be run on an existing stream, including an XZ-compressed one with the extension `.xz`.

```sh
python3 -I check.py certificate.tree
python3 -I arb_check.py certificate.tree
```

In a local run with six parallel jobs the search took about 200 seconds and generated 59,965 leaves. A separate run produced 60,458 leaves. Both passed both verifiers. A zero separator, a missing arc endpoint, truncation, missing blocks, a different target height and an empty stream were all rejected in negative controls.
