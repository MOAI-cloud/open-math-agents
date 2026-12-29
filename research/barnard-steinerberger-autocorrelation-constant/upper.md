# A strict upper bound in Lean

[Upper.lean](Upper.lean) proves
$$
 \boxed{C_{1c}<\frac{1643}{4000}=0.41075.}
$$
This calculation uses a single period and 20 positive frequencies. A tree of 711 polynomial squares rules out the target height. [Sectors.lean](Sectors.lean) proves soundness for arbitrary input trees. Lean checks the supplied tree by kernel reduction. The search and the numerical factorization used to find the squares are unnecessary for verification.

## From the Fourier test to absolute values

Set $c=1643/4000$, $\theta=2247/1000$, $P=2\pi/\theta$. The theorem `exclusion` of [Fourier.lean](Fourier.lean) reduces the strict bound to infeasibility of two positive semidefinite moment matrices. If the matrices existed, the truncated moment theorem applied to both would give a random variable $W$ with $|W|=1$ and a positive measure $\nu$ of mass $R=1-2c$ satisfying
$$
 z_j=\mathbb E W^j,\qquad
 |z_j|^2=b_j+r_j,\qquad
 b_j=2c\operatorname{sinc}(j\theta),\qquad
 r_j=\int\cos(jx)\,d\nu(x)
$$
for $0\le j\le20$. Here $x$ is the angle in radians.

The important quantity is $H=R+b_2$, about $0.0000426$. We have
$$
 0\le R-r_2=H-|z_2|^2\le H,\qquad
 r_j\le R,\qquad
 |r_j-r_{j\bmod 2}|\le\lfloor j^2/4\rfloor H .
$$
For the last inequality bound the absolute difference of successive cosines of the same parity by
$$
 |\cos((j+2)x)-\cos(jx)|
 =2|\sin((j+1)x)\sin x|\le (j+1)(1-\cos(2x)).
$$
Sum and integrate. Thus every even squared length belongs to a short interval. Every odd one belongs to a short interval **after subtraction of $|z_1|^2$**. In particular $0\le |z_5|^2$ gives $|z_1|^2\ge b_1-b_5-6H$.

Use integer units $S=10^9$, $N_j=S|z_j|$ and $T=N_1$. The numerical table in `Upper.lean` bounds $S^2b_j$ by integers. To check it, approximate $\exp(i\theta)$ by
$$
 w=\frac{-62583657985422+77995421360254i}{10^{14}}.
$$
The Taylor polynomial through degree 22 and its remainder give $|\exp(i\theta)-w|\le 2\cdot10^{-13}$. Since $|w|\le1$, taking the $j$th power costs a factor of at most $j$ in this error. The factor $j$ cancels in the sinc formula. Exact Gaussian integer powers and a margin of 80000 units at scale $S^2$ now suffice. The resulting length constraints have the form
$$
 596597387\le T\le 680918608,\qquad l_j\le N_j\le u_j,
 \qquad A_j\le N_j^2-T^2\le B_j\quad(j\ge3\text{ odd}).
$$

## Angular subdivision without evaluating angles

By multiplying $W$ by a unit scalar we can make $z_8$ real and nonnegative. Among the eight remaining rotations choose one maximizing $\Re z_1$. Conjugate if necessary. This places $z_1$ in the first $1/16$ of a turn. In the formal proof `Law.orient` uses a direct comparison with two eighth roots of unity.

Represent a sector by two Gaussian integers $p,q$. A covered point has the form
$$
 z=(s p+t q)^2,\qquad s,t\ge0.
$$
This uses the half angle. The initial choices are $p=q=1$ at index 8 and $p=1$, $q=100000000+19891238i$ at index 1. Every other index starts with the whole plane. For positive determinant, the two sectors $(p,q)$ and $(q,-p)$ cover the plane, since the sign of a square root is immaterial. A sector can be split at an interior ray by two more determinant tests. These rules also cover boundary points and zero.

For $d=(d_x,d_y)$ write $d\cdot z=d_x\Re z+d_y\Im z$. Given an integer $h$, the assertion $d\cdot z\ge h|z|$ becomes nonnegativity of a binary quadratic form on $s,t\ge0$. For $as^2+2bst+ct^2$ it suffices to check
$$
 a,c\ge0,\qquad b\ge0\quad\text{or}\quad b^2\le ac .
$$
On the whole plane use $h\le0$ and $d_x^2+d_y^2\le h^2$.

## One square per terminal region

A leaf supplies a polynomial $Q$ with Gaussian integer coefficients. Expand
$$
 |Q(w)|^2=C-\sum_{j=1}^{20}d_j\cdot w^j \quad (|w|=1).
$$
The integer $C$ is the sum of the squared coefficient lengths. Taking expectations gives $\sum_j d_j\cdot z_j\le C$. This is the entire use of the first moment matrix after obtaining the law of $W$.

For each $j$ the leaf also supplies an integer $k_j$. Use the sector test for $h_j=4(l_j+u_j)k_j$. Then $S d_j\cdot z_j\ge h_j N_j$. The latter quantity has a lower bound linear in $T$ at $j=1$ and constant for even $j$. For odd $j\ge3$ drop subscripts. If $k\ge0$ use $(N-l)(N-u)\le0$, and otherwise use $(2N-l-u)^2\ge0$. This gives
$$
 h N\ge
 \begin{cases}
 4k(T^2+A+lu),&k\ge0,\\
 k(4T^2+4B+(l+u)^2),&k<0 .
 \end{cases}
$$
Sum these lower bounds, then subtract $SC+1$. The leaf proves nonnegativity of this quadratic throughout the interval for $T$ by another binary quadratic test in the two endpoint weights. This contradicts the expected square inequality. Every branch ends in such a contradiction, so the two matrices cannot exist.

## Checking the result

Follow [the build instructions](README.md) with the pinned Mathlib checkout. The final theorem is `Sectors.upper_bound` in the `BarnardSteinerberger` namespace.

* `points_checked` verifies the sinc table.
* `limits_checked` converts it to length constraints.
* `integer_test` checks the complete tree.

The [separate 96-frequency calculation](certificates.md) gives the smaller upper endpoint $0.410395$ outside Lean.
