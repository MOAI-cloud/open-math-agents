# Numerical certificates for the autocorrelation constant

The exact formulas and the connection with the original inequality are in the [main note](README.md). Here we prove

$$
\frac{4103781}{10^7}<C_{1c}<\frac{410395}{10^6}.
$$

The upper calculation rules out a solution of a **single** Fourier test, $U(279631/100000,96)$, at the stated height. Different parts of the certificate may use fewer frequencies, since restricting a positive semidefinite matrix to a principal block preserves positivity. Two smaller calculations give $C_{1c}<0.410400$ using (5) and $C_{1c}<0.410420$ with only 64 frequencies using (4). Both bounds are outside Lean.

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

Use angular coordinates modulo $2\pi$. Let $c=0.410395$ (or $0.410400$ or $0.410420$ for the shorter runs), $L=279631/100000$, $\xi=2\pi/L$, $b_j=2c\operatorname{sinc}(j\xi)$, $R=1-2c$ and $H=R+b_2$. Here $H$ is a scalar unrelated to the lower witness.

By the two moment tests, feasibility would give a probability measure $\mu$ and a nonnegative measure $\rho$ of mass $R$ with

$$
z_j=\int e^{ijx}\,d\mu(x),\qquad
r_j^2=|z_j|^2=b_j+\int\cos(jx)\,d\rho(x),\qquad 1\le j\le N .
$$

We take $N\le96$ in each block. Put $t=r_1$ and $h=r_2$. Rotate the probability measure to make $z_a$ real nonnegative, where the certificate uses $a=8$. A choice among the remaining $a$ rotations, followed if needed by reflection, puts the phase of $z_1$ in $[0,\pi/a]$. These choices also work for zero moments, whose phases can be chosen freely.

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

In the 96-frequency calculation, for some $t$ intervals the choice is the average of $p_j$ for even $j$ from $10$ through $64$ in place of $p_q$. In that case $p_q$ in the following formulas denotes this mean, and the cap on $W$ is the corresponding average of $j^2H/4$. The checkers require complete coverage using one fixed choice of power for each $t$.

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

### Subdividing the radii without branching on them

For a block of type `A`, use the measure $\omega=(1-\cos x)\rho$ and let $B_j=R+b_j$. The identity

$$
(1-\cos x)g_j(x)=1-\cos(jx),\qquad
g_j(x)=j+2\sum_{k=1}^{j-1}(j-k)\cos(kx)
$$

follows by subtraction of adjacent exponentials. Its advantage here is the absence of the extra odd moment in (1). Set $D=B_1-t^2$. Apply the same nonnegative grid construction to $\omega$ and combine the weights at opposite angles. Denote the resulting $M/2+1$ weights by $\omega_i$. Write $g_{ji}$ for $g_j$ evaluated at a node after dividing the cosine coefficients by the corresponding taper factors $s_k$.

For $P_i$ use the same choice of frequency or average of even frequencies as for $W$, now applied to $g_{ji}$. In either representation $W$ is the corresponding average of $B_j-r_j^2$. Thus

$$
\sum_i\omega_i=D,\quad \sum_i\omega_i P_i=W,\quad
\sum_i\omega_i g_{2i}=H-h^2,\quad
\sum_i\omega_i g_{ji}=B_j-r_j^2.
$$

Put $D_-=\max(0,B_1-t_1^2)$ and $D_+=B_1-t_0^2$. Enclosing $D_-$ from below and $D_+$ or $H$ from above is also valid in the next two displays. Choose $\beta,\eta\ge0$ and positive scales $X_i$ satisfying

$$
X_i\ge\frac{w_1+\beta H+\eta D_+}{P_i+\beta g_{2i}+\eta}.
$$

The parameters $w_1,D_+,H$ and every denominator must be positive. The point of this choice is that $\sum_i\omega_i/X_i\le1$, by summing the inequalities for the reciprocals. Complete these weights to a probability distribution by adding a node with $X_i=0$ and all $g_{ji}=P_i=0$. Define

$$
\begin{aligned}
 W_i&=X_iP_i,\qquad Z_i=X_i g_{2i},\qquad Y_{ji}=B_j-X_i g_{ji},\\
 F_i&=\left(1-\frac{W_i}{w_1},\frac{W_i-w_0}{w_1},
 1-\frac{Z_i}{H},1-\frac{X_i}{D_+},\frac{X_i-D_-}{D_+}\right).
\end{aligned}
$$

We have $\mathbb E W_i=W$, $\mathbb E Z_i=H-h^2$, $\mathbb E X_i=D$, $\mathbb E Y_{ji}=r_j^2$ and $\mathbb E F_i\ge0$ componentwise. Individual $Y_{ji}$ and components of $F_i$ may be negative.

For each $j\ge3$, choose $a_j>0$, a mesh of radii from zero to at least $\sqrt{B_j}$, and for each consecutive pair $u<v$ a vector $\gamma_{juv}$ of five nonnegative numbers. Define

$$
U_{ji}=\frac{Y_{ji}+a_j^2}{2a_j},\qquad
L_{ji}=\min\left(U_{ji},\min_{u,v}
\left[\frac{Y_{ji}+uv}{u+v}-\gamma_{juv}\cdot F_i\right]\right).
$$

Then $\mathbb E L_{ji}\le r_j\le\mathbb E U_{ji}$. The upper inequality follows from $(r_j-a_j)^2\ge0$. For the lower one, take any mesh interval containing $r_j$. The expectation of its affine expression is at most $(r_j^2+uv)/(u+v)\le r_j$ because $(r_j-u)(r_j-v)\le0$. The pointwise minimum can only decrease this expectation. This permits precomputing a single list of numbers for all phase boxes of a block.

For a proposed separator, put $V_{ji}=L_{ji}$ if $m_j\ge0$ and $V_{ji}=U_{ji}$ otherwise. For any three real multipliers $\lambda,\zeta,\nu$ a necessary inequality now is

$$
\begin{aligned}
 P(d)\ \ge{}&
 \min_i\left(\lambda W_i+\zeta Z_i+\nu X_i+\sum_{j=3}^N m_j V_{ji}\right)
 -J(\lambda)-\zeta H-\nu B_1\\
 &+\min_{0\le h\le\sqrt H}(\zeta h^2+m_2h)
  +\min_{t_0\le t\le t_1}(\nu t^2+m_1t).
\end{aligned}
\tag{5}
$$

Indeed, the first minimum is bounded by the expectation of the same expression. Substitute the four expectation identities and use $\lambda W\le J(\lambda)$. This gives a lower bound for $\sum_j m_j r_j$, as required by (2).

### Splitting a few magnitudes

The tightest calculation also allows splits of the individual radii $r_j$ for $j\ge3$. At the root each radius lies in $[0,1]$. At a leaf let $[e_j,f_j]$ be the remaining interval. Write $U_j(r)=(r^2+a_j^2)/(2a_j)$ and choose any $d_j\le0$, $b'_j\in\mathbb R$. Define

$$
\Gamma_j=\min_{e_j\le r\le f_j}\big((m_j+d_j)r+b'_j U_j(r)\big).
$$

For the true magnitudes we have $\mathbb E U_{ji}=U_j(r_j)$ exactly. Since $\mathbb E L_{ji}\le r_j$ and $d_j\le0$, we get

$$
m_jr_j\ge\Gamma_j-d_j\mathbb E L_{ji}-b'_j\mathbb E U_{ji}.
$$

Apply this in (2) and use the same expectation identities as in (5). The resulting necessary inequality is

$$
\begin{aligned}
 P(d)\ \ge{}&
 \sum_{j=3}^N \Gamma_j
 +\min_i\left(\lambda W_i+\zeta Z_i+\nu X_i-
      \sum_{j=3}^N(d_jL_{ji}+b'_jU_{ji})\right)\\
 &-J(\lambda)-\zeta H-\nu B_1
 +\min_{0\le h\le\sqrt H}(\zeta h^2+m_2h)
 +\min_{t_0\le t\le t_1}(\nu t^2+m_1t).
\end{aligned}
\tag{6}
$$

The $d_j$ in (6) are extra scalar multipliers, independent of the separating vector $d$ in (2). For $m_j\ge0$ one may set $d_j=-m_j$ and $b'_j=0$ to recover its old contribution. For $m_j<0$ take $d_j=0$ and $b'_j=-m_j$. Then $\Gamma_j\ge0$, with a strict improvement if $a_j$ is outside the interval. This also explains why using $\mathbb E U_{ji}$ as a known quadratic can help even before a split.

The three proof schedules are as follows.

| Option | Target | Frequencies | Blocks of type W | Blocks of type A | Inequalities |
| --- | ---: | ---: | ---: | ---: | --- |
| default | 0.410420 | 64 | 21 | 0 | (4) |
| `--tight` | 0.410400 | 96 | 14 | 19 | (4), (5) |
| `--strong` | 0.410395 | 96 | 13 | 24 | (4), (6) |

Every leaf proves the strict reverse of its necessary inequality. Both verifiers also check all subdivisions and both scalar coordinates. Compactness of the finite-dimensional feasible set therefore gives $C_{1c}\le U(L,96)<0.410395$. The default calculation alone gives $C_{1c}\le U(L,64)<0.410420$.

## Computation and audit

[search.cpp](search.cpp) looks for separating vectors in floating point. Its revised simplex method considers columns for the angular arcs, the probability simplex in (2) and the radial bounds in (4) or (5). A gap between a weighted mean of radii and the magnitude of the corresponding vector mean suggests a phase to split. The angles from a lower construction guide the subdivisions.

[dual.cpp](dual.cpp) searches for leaves of type `D` using a revised dual simplex algorithm. With the four normalization rows fixed, the inverse basis need only store the current active faces and basic weights. When a child adds constraints, the parent dual solution is still feasible in exact arithmetic. The algorithm uses FFTW for the probability grid and scans the power grid directly. Perturbed costs break ties in the search. Each proposed leaf is scored again with the original objective, then verified separately after rounding.

For (5) and (6), [mesh.py](mesh.py) estimates good choices for the tangents by sampling the first polynomial in [data7.json](data7.json). It solves small linear programs on a **subset** of the nodes to choose nonnegative multipliers. It minimizes a weighted sum of the losses $U_{ji}-L_{ji}$ plus a multiple of their maximum. Each loss is the maximum of zero and finitely many affine functions of the multipliers. Both verifiers check the resulting integers on **every** node. Neither the sampled profile nor the linear program needs to be accurate for validity.

[run.py](run.py) builds the search for five choices of $N,M$ in the shorter calculation and eight in each of the others. It verifies all generated trees with [check.py](check.py). The numbers of columns and leaves can vary with the compiler and processor. A failed search is inconclusive. A successful reproduction requires a full `PASS` for the chosen threshold, including the final coverage check.

| Line | Interpretation |
| --- | --- |
| `B N M a c t0 t1` | Start a block. Heights use units $10^{-9}$ and $t$ endpoints use $10^{-6}$. |
| `W q w0 w1 mix ...` | $W$ endpoints use $10^{-9}$. The tangent point interpolates between the radius bounds with weight `mix` in millionths. The remaining $2(N-2)$ integers give the multipliers in (3) in units $2^{-36}$. |
| `A q w0 w1 mix beta eta 0 ...` | Same power endpoints. The mix field is unused. Parameters beta and eta are in millionths. The $N-2$ tangent radii follow in billionths. |
| Mesh for each $j=3,\ldots,N$ in type A | A count $k$, then $k$ radii in units $10^{-7}$, then the $5(k-1)$ weights in units $10^{-10}$ in interval order. |
| `S j x0 ... xr` | Subdivide phase $j$ at the listed endpoints in units of $1/(a2^{36})$ turns. Children occur in order, depth first. For a full circle the starting point is arbitrary. Otherwise the endpoints must agree exactly with the parent. |
| `L lambda ...` | For (4), give $\lambda$ in units $2^{-48}$ and $d$ in units $2^{-32}$. For (5), give $\lambda,\zeta,\nu$ in units $2^{-58},2^{-50},2^{-46}$ and $d$ in units $2^{-42}$. In both cases $d$ lists the $N$ cosine coefficients followed by the $N$ sine coefficients. |
| `R j r0 ... rk` | Split radius $j$ in units $10^{-9}$. This is allowed for $3\le j\le N$ in type A. The endpoints must agree with the parent. |
| `D lambda ...` | Same first line as an `L` leaf for (5), followed by a line giving the pairs $d_j/s_j,b'_j/s_j$ in units $2^{-42}$ for $j=3,\dots,N$. |
| `E` | End a fully traversed block. |

The power index -64 denotes the average described above. The primary checker uses integer arithmetic throughout the comparisons. It brackets $\pi$ by Machin's identity with alternating series bounds and uses a degree-48 Taylor expansion after quadrant reduction. With internal scale $B=10^{32}$, argument reduction costs less than $2/B$. Rounding each term down in the recurrence costs less than $1/B$ per step, with cumulative propagation at most $e^2/B$ per step. The analytic remainder is bounded by $2^{49}/49!$. Together these are below $10^{-20}$. Conversion to the output scale $10^{20}$ thus needs at most two units of enclosure. For the minimum of a sinusoid it checks the endpoints and the antipodal direction to the coefficient vector whenever the arc could contain it.

To compute many grid dot products at once the checker packs one column into one integer with 192 bits per grid point. A bias of $2^{191}$ per slot and an explicit absolute-sum check prevent carries or borrows in the final representation. Missing interval widths are added in the direction that increases the upper bound. Every scalar quadratic is minimized at an endpoint or a stationary point. For (6) the checker converts both multipliers of a pair by using the lower endpoint of its positive taper interval. This is valid because the multipliers are free except for the sign of the first. The Arb verifier uses the actual taper. A gap of zero fails.

[arb_check.py](arb_check.py) is an optional second implementation using Arb ball arithmetic via `python-flint`. It computes the taper by direct sine products, uses the recurrence for $p_j$, rotates each arc onto its bisector and walks the partition with an explicit stack. It independently reconstructs the $t$ intervals fully covered for each power. The integer verifier uses a fixed grid of integer slots, while the Arb calculation evaluates its own enclosures of the trigonometric polynomials.

### Running the verification

Run from this directory. The first three commands generate and check the three schedules. Each checks [lower.py](lower.py) first. Use a new filename for `--keep`, or omit it to discard the stream. The short search needs only Python 3.10 or later and a C++20 compiler. The others also use NumPy and SciPy. The last search links to double-precision FFTW3. The last command below replays its output using only the Python standard library.

```sh
python3 -I run.py -j 4 --keep quick.tree
python3 -I run.py --tight -j 6 --keep tight.tree
python3 -I run.py --strong -j 6 --keep strong.tree
python3 -I check.py --strong -j 4 strong.tree
```

For the optional second check install `python-flint` and add `--arb` to `run.py`, or run the first command below. Both verifiers can also read XZ-compressed streams with extension `.xz`. The second command checks that both implementations reject 15 damaged inputs, including zero separators, missing domains, invalid meshes and missing radius subintervals.

```sh
python3 -I arb_check.py --strong -j 4 strong.tree
python3 -I mutations.py --strong strong.tree
```

Use `--tight` and `tight.tree` for the intermediate bound. For the shorter certificate omit the schedule flag and use `quick.tree`. The corresponding runs test nine and six mutations, respectively. All searches can take `--native` to enable CPU-specific instructions.

### Size of the checks

On a Ryzen 9 7950X3D a short run with four workers took about 194 seconds including compilation, search and both verifiers. It used 59,867 leaves. One proof at $0.410400$ had 200,797 leaves and took approximately 248 seconds for the integer check with four workers and 366 seconds for the Arb check with five workers, after generation. One run at $0.410395$ used 284,874 leaves. An end-to-end rerun with six workers and `--native` used 285,228 leaves and took approximately 28 minutes, including both checks. The uncompressed streams for the three bounds required approximately 45, 300 and 593 MB respectively. They can be regenerated locally from the code here.

The lower construction uses the one-spike family studied by [SeanSagait](https://github.com/SeanSagait/c1c-autocorrelation-certificate) and [Yamaguchi](https://github.com/copull-ai/proofs/tree/48888a0d209e351c619f125962f9de94eb2481d4/certificates/autocorrelation). The upper argument uses the doubled period as in work by [Seelman](https://github.com/Aspect5/teorth-certificates/tree/d8a4994157dad6bcf79aab190815129fef6f3cca/c1c-double-period-note) and [Coleman](https://github.com/c1theo/c1c-barnard-steinerberger-certificate/tree/b999b05a34e2d0ba9988fd55ed20e4899881ff82).
