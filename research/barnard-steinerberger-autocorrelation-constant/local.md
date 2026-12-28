# A strict local maximum for the Barnard–Steinerberger problem

This note gives an exact, polynomial-time computable number $c_*$ associated with the one-atom construction. It proves three things.

1. The original sharp constant $C_{1c}$ is at least $c_*$. A separate finite calculation gives the strict lower bound $C_{1c}>m/10^{100}$ below, without using local optimality.
2. In the space of **all probability measures** with the weak topology, the construction is a strict local maximum up to translation. The same holds on the circle of circumference $2.79631$. In particular this tests splitting, spreading or removing the atom, perturbing the density and adding other singular parts.
3. The equations defining $c_*$ give an algorithm polynomial in the requested number of bits. A faster calculation, checked by integer inequalities, locates it in

$$
\frac{m}{10^{100}}<c_*<\frac{m+1}{10^{100}}.
$$

Here $m$ is the following integer, written on two lines of 50 digits each.

```text
41037819572251545662095970544342518574380502631128
90056497048678810129421334636306551746060449284830
```

**Global status.** It remains to rule out measures of greater height outside this neighborhood. Thus $C_{1c}=c_*$ is a conjecture. The [global formulas](README.md) require no shape hypothesis and give a different, more expensive algorithm. This note gives an analytic proof with integer calculations, separate from the Lean file.

The spike and continuous part follow the family studied in [SeanSagait's construction](https://github.com/SeanSagait/c1c-autocorrelation-certificate) and in subsequent high-precision lower bounds, including [Yamaguchi's certificate](https://github.com/copull-ai/proofs/tree/48888a0d209e351c619f125962f9de94eb2481d4/certificates/autocorrelation). The [tracker](https://github.com/teorth/optimizationproblems/blob/cd6dc4e0180b9adc892092a295fad7ea0419ba33/constants/1c.md) provides further history. The new arguments here concern the equations, derivative jumps, efficient computability and weak local optimality.

## 1. The extended problem and the equations

Write $\widetilde\mu$ for reflection, with conjugation in the complex case. Write $R_\mu=\mu*\widetilde\mu$. Use the same notation for densities and their measures. The height of $\mu$ is the largest $c$ with

$$
R_\mu\ge c\,1_{[-1,1]}\,dt .
$$

On the circle use ordinary length. On the line the supremum of heights over probability measures is exactly $C_{1c}$. A probability density attaining a pointwise lower bound has at least that height. Conversely, smooth a measure by a continuous probability density supported on $[-h,h]$. Its autocorrelation is now at least $c$ pointwise on $[-1+2h,1-2h]$, by convolution with the difference kernel. Rescale to the density $(1-2h)f((1-2h)x)$ and let $h$ decrease to zero. This also explains why the height of a singular example is a lower bound for the original problem.

Put

$$
s_0=0.160197160517,\qquad T_0=2.546936671419,
\qquad J=[T_0-2\cdot10^{-6},T_0+2\cdot10^{-6}].
$$

For $T\in J$ solve on $[0,1]$, with zero extension,

$$
p(t)=[T-R_p(t)]_+,\qquad P(T)=1+\int p .
\tag{1}
$$

Use the unique solution with $\|p-p_0\|_2\le .001$ specified in Section 2. Its positive set is $(s,1]$, where $s=s(T)$, and $p$ is nondecreasing there. The probability measure $(\delta_0+p)/P(T)$ has height $C(T)=T/P(T)^2$. Indeed its difference measure on positive lags has density $p+R_p$. The same value works on the stated circle since the differences lie in $[-1,1]$.

Write $D=[s,1]$, and define the linearization of $R_p$ and its adjoint by

$$
A_p v(t)=\int [p(x+t)+p(x-t)]v(x)\,dx,
\qquad B_p v(x)=\int [p(x+t)+p(x-t)]v(t)\,dt .
$$

These act on the line. An equation on a subinterval restricts its output and extends the unknown by zero. We use

$$
(I+A_p)u=1,\qquad (I+B_p)q=1\qquad\text{on }D .
\tag{2}
$$

The defining scalar equation and answer for this branch are

$$
2T_*\int u_{T_*}=P(T_*),\qquad
c_*=T_*/P(T_*)^2,\qquad
\mu_*=(\delta_0+p_{T_*})/P(T_*).
\tag{3}
$$

The proof below shows existence and uniqueness in $J$ and gives an explicit way to evaluate (3).

## 2. A certified branch and its derivative

### 2.1 Reference data

Run `python3 -I local_check.py` with Python 3.10 or later in the directory containing [the checker](local_check.py), [the reference data](data7.json) and [the higher-order data](jumps.json). It uses the standard library only. All displayed finite decimals in inequalities are exact rationals.

The reference data file lists $s_0$, the denominator $10^{12}$, $T_0$, the knots and three arrays, with all entries except the denominator scaled by that denominator. They define continuous piecewise polynomials $p_0,q_0,u_0$ in the Bernstein basis of degree seven on $D_0=[s_0,1]$, zero elsewhere. Take in-interval values at endpoints unless specified. Write $R_0=R_{p_0}$, $B_0=B_{p_0}q_0$, $A_0=A_{p_0}u_0$. Here are the inequalities used from the first check.

* $p_0(s_0)=0$, $p_0(1)=T_0$, $0\le p_0\le 2.55$, $-10^{-9}\le p'_0\le5.53$, $p_0(.64)>2.279$, $\int p_0<1.492$, $\|p_0\|_2<1.8$. On $[.18,1]$ we have $p_0>.098$.
* On $D_0$, $.101\le q_0\le .815$, $|q'_0|\le2$, $-1.04\le u_0\le1.2$. The first coefficient gives $q_0(s_0)<.102$. Also $.489<\int u_0<.490$ and $\int q_0 R_{u_0}<0$.
* On $D_0$ the residuals $p_0+R_0-T_0$, $q_0+B_0-1$, $u_0+A_0-1$ have absolute values below $2\cdot10^{-11},4\cdot10^{-11},4\cdot10^{-11}$ respectively. Also $|1+\int p_0-2T_0\int u_0|<4\cdot10^{-12}$.
* On $[.15,s_0]$, $R_0\ge T_0$. On $[.15,.161]$, $4.7\le -R'_0\le4.90$. On $(0,.18]$, $-R'_0>3.2$.
* $-B'_0\ge .44$ on $[.159,.64]$ and $-B'_0\le-1.72$ on $[.999,1]$, using one-sided limits.
* $q_0(-x)+B_0(x)<.869$ on $[-1,-s_0]$, and $B_0(x)<.957$ for $x\in[1,2]$. With $L=2.79631$, $q_0(-x)+B_0(x)+B_0(x+L)<.826$ on $[-1,2-L]$.

The derivative bound from below for $p_0$ shows that its zero extension has total variation at most $2T_0+2\cdot10^{-9}<6$.

These checks have no quadrature error. The program expands each spline as a sum of $(t-x)_+^k$ using jumps in its Taylor coefficients. A Bernstein piece of degree $d$ and length $h$ has order-$k$ Taylor coefficients at its endpoints equal to the first and last $k$th forward differences times $\binom{d}{k}h^{-k}$. Reflection replaces a knot $x$ by $-x$ and multiplies by $(-1)^{k+1}$, since the reflected polynomial tails cancel. Convolution of two truncated powers adds their knots and gives degree $k+j+1$ with multiplier $k!j!/(k+j+1)!$. On each interval the checker translates the polynomial, rescales to the unit interval and converts back using $t^k=\sum_{i=k}^d \binom{i}{k}\binom{d}{k}^{-1}b_{i,d}(t)$, with $b_{i,d}$ the Bernstein basis. Bounds on coefficients bound the whole polynomial. Derivative bounds apply on the individual pieces. Continuity or any jumps needed at a knot are checked separately.

### 2.2 A uniform inverse bound

We work first on $E=[.15,1]$. The symmetric part of $A_{p_0}$ has kernel

$$
K(x,y)=p_0(x+y)+\tfrac12 p_0(|x-y|).
$$

Divide $E$ into 85 cells of length $.01$. Use midpoint values in this formula, taking $p_0(1)=0$ for this step only, and round each sampled $p_0$ down to a multiple of $10^{-5}$. Call the matrix of kernel values $K_m$. The checker proves positivity of all leading principal minors of $.62 I+K_m/100$ by fraction-free elimination after multiplication by a positive integer. The step operator vanishes on the orthogonal complement of the cell constants.

For each fixed $x$, at most one cell in $y$ crosses the jump at $x+y=1$, apart from null boundaries. The same holds with the variables exchanged. Elsewhere the Lipschitz bound 6 applies to the zero extension below $s_0$ and to the polynomial up to its left limit at 1. The integral of the absolute error in either variable is at most

$$
.85\cdot1.5(6\cdot.01+10^{-5})+.01\cdot2.55<.103 .
$$

The Schur bound now gives coercivity at least $.277$ for $I+A_{p_0}$. For $\|v-p_0\|_2\le .001$ on $E$, the operator perturbation has norm at most $2\|v-p_0\|_1\le .002$ by Young's inequality. In particular on $E$ or any subinterval

$$
\langle h,(I+A_v)h\rangle\ge\tfrac14\|h\|_2^2,
\qquad \|I+A_v\|_{2\to2}\le1+2\|v\|_1\le4 .
\tag{4}
$$

The same estimates hold for the adjoint. Both inverses exist with norm at most 4, since the lower bounds give closed range and zero orthogonal complement. When $\|v\|_\infty\le2.55$, either inverse has sup norm at most $1+5.1\cdot4<22$ by substitution in the equation. Duality gives the same $L^1$ estimate for bounded inputs.

### 2.3 Solving the obstacle equation

On the closed $.001$ ball about $p_0$ in $L^2(E)$ iterate

$$
v\longmapsto\left[v-\frac{v+R_v-T}{64}\right]_+ .
$$

The difference of the terms before projection uses $I+A_{(v+w)/2}$ exactly. By (4) the squared Lipschitz factor is at most $1-1/128+1/256$, hence the factor is below $.999$. The displacement at $p_0$ is at most $\eta/64$, where $\eta=|T-T_0|+2\cdot10^{-11}$, including on the zero set. The map preserves the ball and has a unique fixed point there.

Start also with the running maximum of $p_0$ on $E$, within $10^{-9}$ of it. The iterates are nondecreasing because $R_v(t)=\int v(y)v(y-t)\,dy$ decreases for $t\ge0$ when $v$ is nonnegative, nondecreasing up to 1 and zero thereafter. The limit has a continuous representative on $E$ from (1). Comparing the fixed point inequality with $p_0$ in (4) gives

$$
\|p-p_0\|_2\le4\eta,\qquad
\|p-p_0\|_\infty\le\eta+(\|p\|_2+\|p_0\|_2)4\eta .
\tag{5}
$$

Indeed $p+R_p-T$ vanishes where $p>0$ and is nonnegative elsewhere. Its pairing with $p-p_0$ is nonpositive. The reference residual has favorable sign off $D_0$ apart from the error $\eta$. The second estimate follows by the scalar projection and Cauchy–Schwarz.

Thus the two bounds are $8.1\cdot10^{-6}$ and $4\cdot10^{-5}$, improving to $8\cdot10^{-11}$ and $4\cdot10^{-10}$ at the center. The same sup estimate holds for the change in $T-R_p$. The reference slope around $s_0$ puts the crossing within $10^{-5}$ of $s_0$ (within $10^{-10}$ at the center), with $R_p(.15)>T$. Monotonicity then extends (1) down to 0 with $p=0$. We have $0\le p\le T$ and $p=T$ on $[1-s,1]$.

For details on regularity, $p$ extended by zero to the left is increasing up to 1. On positive lags the resulting translation estimate for $R_p$ is $T^2|h|$ by integrating the change of the increasing factor $p(y-t)$ against $p(y)$. In particular $p$ is Lipschitz up to its left limit at 1. Write $g=p'$ inside $(0,1)$, extended by zero, so the distributional derivative on the line is $g-T\delta_1$. For $t>0$,

$$
-R'_p(t)=\int g(y)p(y+t)\,dy,\qquad
R''_p(t)=Tg(1-t)-R_g(t).
\tag{6}
$$

The second identity holds weakly, the first continuously. In the first integral replace $p$ and $g$ by their reference analogues. An integration by parts on the derivative difference bounds the error by $(2T+\|p_0'\|_1)\|p-p_0\|_\infty<.001$, with $p_0'$ taken inside the interval. One can first change $g$ while retaining $p(y+t)$, whose total variation is $2T$ and whose support excludes $y=1$. Thus the crossing is unique, $4.6<-R'_p<5$ throughout $[.15,.161]$, and

$$
d=p'(s+)=-R'_p(s)\in(4.6,5).
$$

Comparing two solutions as in (5) proves Lipschitz dependence of $p$ in $L^2$ and sup norm on $T$ with $\eta=|T-T'|$. The crossing estimate gives Lipschitz dependence of $s$. Formula (6) then gives continuity of $g$ in $L^1$ as $T$ varies, since $g=-R'_p$ on $D$ and vanishes elsewhere. The second derivatives in (6) are uniformly bounded and continuous in $L^1$ on compact subsets of the positive half-line as functions of $T$.

### 2.4 Linear equations and the maximizing parameter

The solution $u$ in (2) is $\partial_T p$ in $L^2$. To see this, write $\Delta p=p_{T+h}-p_T$. The difference of (1) on the common active set gives

$$
(I+A_p)\Delta p=h-R_{\Delta p}.
$$

The last term is $O(h^2)$ uniformly by (5). On the symmetric difference of the two active sets the terms are $O(|h|)$ and the length is $O(|h|)$. Restricting $\Delta p$ to $D$ costs $O(|h|^{3/2})$ in $L^2$. Apply (4) and divide by $h$. The same difference-of-equations argument in (2), using the uniform inverse bound and the shrinking symmetric difference, gives $L^2$ continuity of $u,q$ in $T$. In particular $P$ is continuously differentiable, with $P'=\int u=\int q$ by adjointness.

Here are useful uniform bounds for (2). Extend the approximants off $D_0$ by using $\bar q_0=1-B_0$, $\bar u_0=1-A_0$ throughout. They are Lipschitz with constant 16 by the translation estimate $2\operatorname{Var}(p_0)\cdot1.2<16$, and have absolute value below $1.3$ on $D$. Restrict them to $D$ in their respective equations. Either sup residual is bounded by

$$
2\cdot1.2\|p-p_0\|_1+2T(1.3|s-s_0|+4\cdot10^{-11}).
$$

Multiplying by 22 gives a sup error below $.002$ on $D$, and below $2.5\cdot10^{-8}$ at $T_0$. With zero extensions this yields

$$
\begin{split}
& .098\le q\le .82,\qquad q(s)\le .105,\qquad |u|\le1.21\quad\text{on }D,\\
& \|q-q_0\|_1,\ \|u-u_0\|_1 < .0021
\quad(2.6\cdot10^{-8}\text{ at }T_0).
\end{split}
\tag{7}
$$

In particular $P'>.48$. Since $(I+A_p)p=2T-p$ on $D$, the scalar function

$$
F(T)=2TP'(T)-P(T)=\int pq-1
\tag{8}
$$

has $|F(T_0)|<2\cdot10^{-7}$ by the reference inequalities and (5), (7).

We need a genuine sign change with strict monotonicity. By (7) and the reference sign, $\int qR_u<.01$. Indeed the error is at most $.0021(1.21^2+2\cdot.815\cdot1.21)<.01$. With subscripts $h$ indicating $T+h$, set $e_h=p_h+R_{p_h}-(T+h)$ on $[0,1]$. Testing the difference equation on $D$ against $q$ gives the exact identity

$$
\begin{split}
P(T+h)-P(T)={}&h\int q-\int qR_{\Delta p}\\
&+\int_{D\setminus D_h}q e_h
+\int_{D_h\setminus D}(1-B_pq)p_h .
\end{split}
$$

The last two terms are nonnegative for small $h$. The last factor $1-B_pq$ is continuous and equals $q(s)>0$ at the moving boundary. Since $\Delta p/h\to u$ in $L^2$, the function $P(T)+.02T^2$ lies strictly above each tangent locally away from the contact point. It is convex on $J$. Otherwise its difference from a chord would have a positive interior maximum, contradicting the strict local tangent property. In distributional derivatives, $P''\ge-.04$, so

$$
F'=P'+2TP''\ge.48-.08T>.25.
\tag{9}
$$

Equivalently $F(T_2)-F(T_1)\ge (T_2-T_1)/4$ for $T_2>T_1$. This proves the claimed unique interior root in (3). Since $C'=-F/P^3$, it is the strict maximum of $C$ on $J$.

## 3. A supporting function and a curvature inequality

In this section take $T=T_*$. Use endpoint traces from inside $D$. For any $y$ put

$$
H(y)=q(|y|)+B_pq(y).
$$

We prove

$$
H=1\quad\text{on }\{0\}\cup D,\qquad H<1\quad\text{elsewhere},
\tag{10}
$$

and

$$
G=\tfrac12\int_D q(t)R''_p(t)\,dt
>1.8>\tfrac52 d q(s).
\tag{11}
$$

The equality in (10) is (2) and (8). For the part of (10) away from the origin, the estimates of Section 2.1 persist with room to spare. In fact

$$
\|B_pq-B_0\|_\infty
\le 2\cdot .815\|p-p_0\|_1+2T\|q-q_0\|_1<.011.
$$

On $[-1,-s]$, compare $q(-y)$ with $q_0$ at $\max(-y,s_0)$ using (7) and the Lipschitz estimate for $\bar q_0$. The error is below $.0022$. Moving the argument of $B_0$ by $10^{-5}$ costs at most $.00016$. These bounds prove (10) for $y\le-s$ and $y>1$, using also the vanishing outside $[-1,2]$. On the circle the same conclusion holds for the periodization of $H$. In the fundamental interval $[-1,L-1)$ the only extra term is $B_pq(y+L)$ on $[-1,2-L]$, which is covered by the $.826$ bound. For $-s<y<0$, the integral $\int p(t+y)q(t)\,dt$ is strictly less than $\int pq$ by monotonicity and strict increase near $s$.

For $0<y<s$ a first-order estimate would lose a cancellation. To verify the needed signs, differentiate (2) in the interior,

$$
q'(x)=Tq(1-x)-\int [g(x+t)+g(x-t)]q(t)\,dt .
\tag{12}
$$

Thus $q$ is Lipschitz on $D$ and $q'\ge-2.1$ almost everywhere, since the two intervals in the integral are disjoint and $\int g=T$. Also $q'\ge0$ up to $.64$ on $D$, and $q'(1-)<-1.68$. Here are details of the comparison with $-B'_0$. For $s<x<.64$ the argument $1-x$ is in both active intervals. The change in the first term is at most $.006$ there and it vanishes near 1. Changing $q$ in the integral costs at most $2\cdot6.51\cdot .0021$. For each of the two changes from $g$ to $p'_0$, integrate by parts including the jump at 1. The error is at most

$$
4\cdot10^{-5}\operatorname{Var}(q_0)+2\cdot10^{-6}\|q_0\|_\infty<.00014,
$$

since the zero extension has variation below $3.4$. The total error is below $.034$. Existence of the limiting derivative at 1 follows from (12).

On the interior of $D$, (6) also gives $A_p g(t)=T p(1-t)$ by integration by parts in the other factor. Pairing $(I+A_p)g$ with $q$ yields $\int qg=Tq(1)$. Consequently $W=1-H$ has $W(0)=W'(0+)=0$. Differentiation for $0<y<s$, transferring the derivative of $g$ to $q$ by the change of variable $v=t+y$, gives

$$
W''(y)=-Tq'(1-y)+q(s)g(s+y)+\int_s^{1-y}q'(t)g(t+y)\,dt .
$$

These derivatives are valid almost everywhere with $W'$ absolutely continuous on the right-hand interval. By (12), $-q'(1-y)\ge .098p(.64)$ since $1-y-s>.64$. By (6), $g(s+y)\ge\int_s^{.64}g(v)p(v)\,dv=p(.64)^2/2$, using $.64+2s<1$. The last integral is at least $-2.1(T-p(.64))$. Since $p(.64)>2.27$, this gives $W''>0$. This proves (10).

Finally, (6) and (12) at 1 give $2G=-Tq'(1-)-\int qR_g$. Integration by parts gives a second expression,

$$
2G=q(s)d+\int_D q'g=q(s)d-Tq'(1-)-2\int qR_g .
$$

The last equality expands (12) and changes variables in the two double integrals. Hence $\int qR_g=q(s)d$. Using $T>2.54$, $d<5$ and (7) proves (11).

## 4. Weak local optimality

**Theorem.** There is a weak neighborhood of $\mu_*$ among probability measures on the line such that any member of height at least $c_*$ is a translate of $\mu_*$. The same statement holds on the circle of circumference $2.79631$. Reflection gives the corresponding result at the reflected profile.

Weak convergence permits large oscillations in a density and even allows an atom to be approximated by diffuse measures. The argument below tests the excess correlation against a function depending on the competing measure. The effect of spreading the atom is measured by a variance. A finite convolution sum removes the terms involving the unknown tail up to an error smaller than this variance and the mass of exceptional terms.

### 4.1 A competitor and its Fourier coefficients

Suppose there is a sequence of counterexamples $\mu_n$ converging weakly to $\mu_*$. The probability spaces in question are metrizable for weak convergence, so it suffices to rule this out. Fix a small radius $r>0$ for the moment. Split $\mu_n$ at the core $[-r,r]$ and the tail $[s_*-r,1+r]$, where $s_*=s(T_*)$. Divide by the core mass $a_n$. Use the notation

$$
\mu_n/a_n=\tau+\nu+\epsilon,
$$

in which $\tau$ is the core probability, $\nu$ the tail and $\epsilon$ the remaining nonnegative measure. Now $a_n\to1/P(T_*)$, $\tau\to\delta_0$, $\nu\to p_*\,dt$ weakly and $\|\epsilon\|\to0$. For a measure, $\|\cdot\|$ denotes total variation. Set

$$
T=c_*/a_n^2,\quad p=p_T,\quad s=s(T),\quad
S=R_\tau,\quad V=\int y^2\,dS(y),\quad
\beta=\widetilde\tau*\nu,\quad \Delta=\beta-p\,dt .
$$

Along the sequence $T\to T_*$, so (1)–(2) apply. The mass inequality and the excess measure are

$$
\int d\Delta+\|\epsilon\|=1/a_n-P(T)\le0,\qquad
E_n=R_{\tau+\nu+\epsilon}-T1_{[-1,1]}\,dt\ge0 .
\tag{13}
$$

The mass inequality follows from $C(T)\le c_*$, with equality only at $T_*$. In the core and tail calculations on the circle we use their ordinary lifts to the line. All their differences lie strictly inside the centered fundamental interval. Contributions from $\epsilon$ will be evaluated periodically as appropriate.

The signed measures $\Delta$ converge weakly to zero on a common compact set. More strongly,

$$
\sup_{I,\xi}\left|\int_I e^{i\xi x}\,d\Delta(x)\right|\longrightarrow 0 ,
\tag{14}
$$

where $I$ ranges over intervals and $\xi$ over real frequencies, also for the lifted measures. For bounded frequencies this follows from weak convergence and the nonatomic limit of $\beta$. To handle a sequence $|\xi_n|\to\infty$, take subsequential weak limits of the twisted core and tail. They have the form $z\delta_0$ and $h(x)\,dx$, with $|h|\le p_*$. On compact subintervals of $(s_*,1)$ the positive excess $E_n$ tends to zero in mass by (13) and the exact limiting profile. Thus the twisted correlation tends weakly to zero there, by the Riemann–Lebesgue lemma on the box term. Terms involving $\epsilon$ vanish even on the circle. Passing to the limit in the remaining convolutions gives

$$
\bar z h+R_h=0\quad\text{on }(s_*,1).
$$

If $z\ne0$, then $h=0$ on $(1-s_*,1)$ because $R_h$ vanishes there. Every such shortening of the upper end of the support shortens that of $R_h$ by another $s_*$, so finitely many steps give $h=0$. In either case the twisted $\beta$ has zero limit. This proves (14) for the full interval. Moving endpoints cause no problem since, on taking converging subsequences of endpoints, the boundary strips have vanishing limiting mass for both positive parts used to form $\Delta$.

Write $\xi_0=(\beta-T1_{[0,1]}dt)_+$ for the positive part of this signed measure and $e=\|\xi_0\|$. Since $\beta$ is supported at positive lags, $\xi_0\le E_n$ there. Moreover $e\to0$, by the same excess argument in the interior and control by $\beta$ at the ends. Decompose

$$
\Delta=\delta\,dt+\xi_0,\qquad
\delta\,dt=\beta-\xi_0-p\,dt .
$$

The signed density $\delta$ is uniformly bounded in $L^1$ and $L^\infty$ and satisfies (14). Its convolutions satisfy two useful estimates, valid also after reflection or restriction of any factor to an interval.

* A product by convolution of two such densities is $o(1)$ in $L^2$ and $O(1)$ in sup norm, by Plancherel, (14) and Cauchy–Schwarz.
* A convolution of at least three has sup norm $o(1)$ by the first estimate and one more application of Cauchy–Schwarz.

Here and below we use bounded numbers of factors on a common compact set.

### 4.2 A finite convolution sum

Use $b=.87$ and a fixed smooth cutoff $0\le\chi\le1$ equal to 1 up to $.90$ and 0 from $.99$ onward. Take $r$ sufficiently small throughout, for example below $.001$, and $n$ sufficiently large depending on $r$. We may take $|s-s_*|<r$. The supports of $S$ and $\Delta$ are contained in $[-2r,2r]$ and $[s-3r,1+3r]$, respectively. Powers and products of measures in this section denote convolution, with zeroth power the unit point mass. Write $B=B_p$. It commutes with convolution by $S$, because $Bv=p*(v+\widetilde v)$ and $S$ is even.

Choose $h$ continuous on $[0,1]$ satisfying

$$
f=1_D\chi h,\qquad
v_0=\sum_{k=0}^4(-\Delta)^k*S^{4-k}*f,\qquad h=1-Bv_0\quad\text{on }[0,1].
\tag{15}
$$

We extend $f$ by zero outside $D$. The factor at the lower step uses the right-hand trace. These equations are solvable for all sufficiently large $n$, with $h$ uniformly bounded and Lipschitz and $h\to q_*$ uniformly on the limiting active interval.

Here is a compactness proof. The operator taking $h$ to $Bv_0$ maps the unit ball to a uniformly bounded Lipschitz family since $p$ has uniformly bounded variation. On any uniformly convergent sequence $h_n\to h_\infty$, we have $f_n\to f_\infty=1_{D_*}\chi h_\infty$ in $L^1$. The sum $v_0$ then tends in $L^1$ to $f_\infty$, and $Bv_0$ tends uniformly to $B_{p_*}f_\infty$. This uses continuity of translation in $L^1$ and weak convergence of the measures on compact support. For example approximate the fixed input in $L^1$ by a continuous compactly supported function and use uniform convergence of the convolutions on it. For $x\in D_*$ only inputs $0\le t\le1-s_*<.90$ enter $B_{p_*}f_\infty(x)$. The limiting homogeneous equation has only the zero solution by (4) on $D_*$ and then by substitution on the rest of $[0,1]$. If the operators $I+(h\mapsto Bv_0)$ were not bounded below uniformly, a sequence of unit inputs with outputs tending uniformly to zero would have a uniformly convergent subsequence by the Lipschitz compactness just proved. Its limit would be a nonzero homogeneous solution. The Fredholm alternative for compact operators now gives existence and uniform bounds. Passing to the limit in (15) gives $h_\infty=q_*$ on $D_*$ and fixes the extension uniquely.

In particular $f$ has uniformly bounded variation. By (14) at frequency zero, $\|\Delta*f\|_\infty=o(1)$, using integration against the primitive of $\Delta$ or the interval representation of bounded variation functions. This also applies to further convolutions with bounded measures. Thus $v_0=S^4*f+o(1)$ uniformly, with exact equality in a fixed neighborhood of $s$ by support.

### 4.3 The correction and the test function

Write $\mathcal L=S^5-I$, where $I$ here means the identity for convolution. Introduce

$$
\begin{split}
v_1^\circ &= \mathcal L*\left(S^3*Bf
-S^2*B(\Delta*f)-S^2*\Delta*Bf\right),\\
v_1&=1_{[s+12r,\infty)}v_1^\circ,\qquad v=v_0+v_1.
\end{split}
\tag{16}
$$

The parenthesis is uniformly Lipschitz, so $\|v_1^\circ\|_\infty=O(r)$, also $o(1)$ for fixed $r$ as $n\to\infty$. Moreover

$$
\|v_1^\circ\|_1=O(V).
\tag{17}
$$

In fact $Bf$ has second distributional derivative a finite measure of uniformly bounded variation, by convolving the first derivatives of the two bounded variation factors. The same holds for $B(\Delta*f)$ and the other terms. For such a function $U$,

$$
\|\mathcal L*U\|_1\le\tfrac12\int y^2\,dS^5(y)\,\|U''\|
=\tfrac52 V\|U''\|.
\tag{18}
$$

This follows by integrating the centered second difference against the symmetric measure $S^5$, using the triangular kernel of integral $y^2$. The variance identity follows from independence and zero mean.

Use the following bounded Borel test, with ordinary pointwise convolutions of the chosen representatives,

$$
w(x)=
\begin{cases}
(S*v)(x),&0\le x\le b,\\
1-Bv(x)-(\Delta*v)(x),& b<x\le1,\\
0,&\text{elsewhere}.
\end{cases}
\tag{19}
$$

It is nonnegative. It vanishes below $s-10r$. Near $s$, up through $s+9r$, it equals $S^5*f\ge0$ by support and the cutoff in (16). To see positivity also from $s+9r$ up to $s+10r$, the convolution $S^5$ has at least half its mass on nonpositive arguments, and $h$ is bounded below near $s$. Further up to $b$ use (15), (7) and the uniform $o(1)$ terms. On $(b,1]$ use $\|\Delta*v_0\|_\infty=o(1)$ as above and convergence of $Bv$ to $B_{p_*}f_\infty$. Thus $w$ tends to $q_*$ away from the endpoints of its limiting interval, uniformly on closed subintervals away from them. At either endpoint the upper limit along moving points is at most the interior trace. At $s_*$ this follows directly from $S^5*f$, the sup error and $0\le\chi\le1$. All these claims hold for fixed small $r$ as $n\to\infty$.

The total contribution $O_\epsilon$ to $\int w\,dE_n$ of pairs involving $\epsilon$ satisfies, for each fixed $r$ and sufficiently large $n$,

$$
O_\epsilon\le (1-\kappa_r)\|\epsilon\|,\qquad \kappa_r>0 .
\tag{20}
$$

Indeed each point $x$ off the core and tail pairs with $\tau+\nu$ with weight $\int [w(x-y)+w(y-x)]\,d(\tau+\nu)(y)$. Its upper limit along any converging sequence of such $x$ is at most $H$ at the limit point, using (10) with the limiting profile. For the core this follows from concentration at zero and the upper traces of $w$. For the tail it follows by excluding shrinking strips at the finitely many step endpoints, since the limiting tail has a density. For the circle use the periodization in (10). On the line the weight vanishes sufficiently far away. The compact part outside the two open intervals of radius $r$ around the limiting support has a strict margin by upper semicontinuity of $H$. The remaining pairs cost $O(\|\epsilon\|^2)$ and are absorbed.

We can now take a diagonal subsequence with $r\downarrow0$, choosing $n$ sufficiently large at each radius for (20), the support conditions and the stated convergences. Constants in all $O(\cdot)$ bounds apart from $\kappa_r$ can be chosen independently of $r$, by the same compactness arguments. In particular (14) continues to hold.

### 4.4 Testing the excess

The tail differences $R_\nu$ and the autocorrelation $R_p$ are supported strictly below $b$ on the positive side. Since $S*v$ vanishes for negative arguments, and $S*R_\nu=R_\beta$,

$$
\int w\,dR_\nu=\int v\,dR_\beta,\qquad
\int w R_p=\int v(S*R_p).
$$

The core differences lie where $w=0$. Expanding $R_\beta$ about $p$ and using (1) gives

$$
\begin{split}
\int w\,dE_n={}&\int d\Delta+
\int (w+Bv+\Delta*v-1)\,d\Delta\\
&+\int v(R_p-S*R_p)+\int_0^s w(R_p-T)+O_\epsilon .
\end{split}
\tag{21}
$$

The linear correlation term is $Bv$ by adjointness. The quadratic term is $\int v\,dR_\Delta=\int(\Delta*v)\,d\Delta$, with one orientation only. On $(b,1]$ the coefficient in the second integral in (21) is zero. On $(1,1+3r]$ it is at most $-c_0$ for an absolute $c_0>0$ by convergence of $Bv$, (7) at the right endpoint, and the sup bound for $\Delta*v$.

The first integral on the second line of (21) is

$$
-(G+o(1))V .
\tag{22}
$$

Indeed the support of $v$ stays in a compact subinterval of $(0,\infty)$. Formula (6) and continuity of translations in $L^1$ give convergence of the centered second difference divided by $y^2$ to $R_{p_*}''$ there in $L^1$, uniformly along the sequence for $0<|y|\le2r$. Now $v$ is uniformly bounded and converges in $L^1$ to $f_\infty$, which agrees with $q_*$ on the part of $D_*$ where $R_{p_*}''$ is supported. This proves (22) by evenness of $S$, including the case $V=0$.

### 4.5 Cancellation on the lower interval

Put $I_0=[s-3r,b]$. For $x\in I_0$ the term $\Delta^5*f$ vanishes, since $5(s-3r)+s>b$. Multiplying (15) by $S+\Delta$ telescopes to $S^5*f$ there. Since $\chi=1$ on the arguments in use, we obtain on $I_0$

$$
(S+\Delta)*v_0+Bv_0-1=-Z-\mathcal L*Bv_0,
\qquad Z=S^5*(h1_{\{x<s\}})\ge0 .
\tag{23}
$$

Only values of $h$ in $[0,1]$ enter this formula. We claim the remaining error, integrated against $\Delta$, satisfies

$$
\left|\int_{I_0}\left[(S+\Delta)*v_1+Bv_1-\mathcal L*Bv_0\right]d\Delta\right|
\le o(1)V+o(1)e .
\tag{24}
$$

First, $Bv_1$ pairs to $o(V)$ by (17), since for each $t$ the integral of $p(x+t)+p(x-t)$ against $\Delta|_{I_0}$ is uniformly $o(1)$ by (14) at zero and bounded variation of $p$.

Next replace $v_1$ temporarily by $v_1^\circ$ in the convolution with $S+\Delta$. Expanding (16) gives

$$
(S+\Delta)*v_1^\circ=\mathcal L*\left(
S^4*Bf-S^3*B(\Delta*f)
-S^2*\Delta*B(\Delta*f)-S^2*\Delta^2*Bf\right).
$$

The first two terms cancel the terms of order zero and one in $\Delta$ in $\mathcal L*Bv_0$, because $B$ commutes with $S$. In all remaining terms, including the pairing with $\Delta|_{I_0}$, there are at least three signed factors. Indeed

$$
B(\Delta^k*f)=\Delta^k*p*f+\widetilde\Delta^k*p*\widetilde f .
$$

Move these factors, reflecting as necessary, to the other side of the integral. The kernel $\mathcal L*(p*f)$ or $\mathcal L*(p*\widetilde f)$, possibly convolved with powers of $S$, is $O(V)$ in $L^1$ by (18) and $O(r)$ in sup norm by the Lipschitz bound. With only density factors the convolution on the other side is $o(1)$ in sup norm by Section 4.1. Any term involving $\xi_0$ costs $O(re)$ using total variation.

It remains to justify the cutoff in (16). The discarded part lies below $s+12r$. With $\Delta$ in (16) replaced by $\delta\,dt$, the function $v_1^\circ$ is $O(V)$ in sup norm there. To see this, $p'=g-T\delta_1$ in the distributional sense, and $f'$ consists of a uniformly bounded density and the jump at $s$. Thus $(Bf)''$ is a bounded density apart from possible atoms at $1-s$ and $1+s$, both separated from this region even after the small shifts by powers of $S$. Terms with a bounded density factor $\delta$ have bounded second derivative after convolution, everywhere. The centered difference estimate now gives the claimed pointwise bound.

In the $S$ term the cutoff error pairs with the bounded density on a strip of length at most $17r$ inside $I_0$, giving $O(rV)$. In the $\Delta$ term the two remaining densities convolve, after reflection and restriction, to $o(1)$ in $L^1$ by Section 4.1 and compact support. Pairing this with the discarded portion costs $o(V)$. Terms involving $\xi_0$ again cost $O(re)$, since the uncut centered differences of the Lipschitz kernels are $O(r)$, including when a measure of mass $e$ occurs inside (16). This proves (24).

### 4.6 The two edge terms and equality

We are left with $-\int_{I_0} Z\,d\Delta$ and the gap integral in (21). Keep the favorable term $-\int_{I_0}Z\,d\beta$. Writing $Y$ for a random variable with law $S^5$, we have

$$
\begin{split}
\int_{I_0}Zp &\le (d_*q_*(s_*)+o(1))\,\mathbb E[(Y_+)^2]/2,\\
\int_0^s w(R_p-T)&\le(d_*q_*(s_*)+o(1))\,\mathbb E[(Y_-)^2]/2 .
\end{split}
\tag{25}
$$

For the first line set $x=s+z$ with $z\ge0$. The integrand vanishes unless $Y>z$ in the convolution, and $p(s+z)=(d_*+o(1))z$ for $0\le z\le10r$ by (6). The factor $h$ there tends uniformly to $q_*(s_*)$. Integrate $z$ from 0 to $Y_+$. For the second line take $x=s-z$. Here $w=S^5*f$ requires $Y\le-z$, and $R_p(s-z)-T=(d_*+o(1))z$. The total cost in (25) is at most $(5d_*q_*(s_*)/2+o(1))V$.

For some fixed $c_1>0$, $w+Z\ge c_1$ on $I_0$. Near the lower edge through $s+9r$ the sum is $S^5*h$ on the relevant arguments. Above it the positive bound on $w$ in Section 4.3 applies. Also $w\ge c_1$ on $(b,1]$ after decreasing $c_1$ if necessary. Because $\xi_0\le E_n$ and $\xi_0\le\beta$, we have

$$
\int w\,dE_n+\int_{I_0} Z\,d\beta+c_0\beta((1,1+3r])
\ge\min(c_0,c_1)e .
$$

Combining (13) and (20)–(25) gives

$$
(\min(c_0,c_1)-o(1))e+
(G-5d_*q_*(s_*)/2-o(1))V+\kappa_r\|\epsilon\|
\le 1/a_n-P(T)\le0 .
$$

By (11) this forces $e=V=\|\epsilon\|=0$ and $T=T_*$. The core is a point mass. In particular $S$ is the identity and $v_1=0$. All errors in (24) are zero. The same inequalities imply $\int w\,dE_n=\int_{I_0}Z\,d\beta=0$. Thus $\beta$ is a bounded density supported on $D$, since $e=0$ and now $Z=h>0$ just below $s$. Also $w>0$ on $D$. It follows that $\beta+R_\beta=T$ almost everywhere on $D$ because $R_\nu=R_\beta$. Subtraction yields

$$
(I+A_p)\Delta=-R_\Delta\quad\text{on }D .
$$

By Plancherel, $\|R_\Delta\|_2\le\|\widehat\Delta\|_\infty\|\Delta\|_2$. Equations (14) and (4) force $\Delta=0$. This makes the competitor a translate of $\mu_*$, the desired contradiction.

## 5. Evaluating the local constant in polynomial time

Here polynomial time refers to bit complexity in the requested number of binary digits. We give a deliberately simple complexity proof. Section 6 uses a faster method for the displayed digits.

### 5.1 A signed equation with rational endpoints

For rational $T\in J$ and rational $r\in[s_0-2\cdot10^{-5},s_0+2\cdot10^{-5}]$ solve

$$
a+R_a=T\quad\text{on }[r,1],\qquad a=0\quad\text{elsewhere}.
\tag{26}
$$

Use the signed branch near $a_0=p_0 1_{[r,1]}$. To evaluate it, take the holomorphic extension $R_v(t)=\int v(y)v(y+t)\,dy$ without conjugation. On this interval put

$$
\Phi(v)=v-(v+R_v-T)/64,
\qquad a(z)=a_0+z(\Phi(a(z))-a_0).
\tag{27}
$$

On the complex $L^2$ ball of radius $.0005$ about $a_0$, the Lipschitz bound for $\Phi$ is below $.999$. Indeed $\|a_0-p_0\|_2\le 6(2\cdot10^{-5})^{3/2}<10^{-6}$. The real derivative estimate from (4) at $a_0$ extends to the complex Hilbert space with unchanged norm, and its change on the ball is at most $.001/64$. The $L^2$ norm of $a_0+R_{a_0}-T$ on $[r,1]$ is below $10^{-5}$. For $r<s_0$ use the slope bound and the length $2\cdot10^{-5}$ on the extra interval. For $r>s_0$ use the norm bound on $a_0-p_0$ and Cauchy–Schwarz. Consequently (27) maps the ball into itself and is contractive even for $|z|\le1.0001$.

Successive iteration gives a holomorphic solution in the disk, with norm below 2. At $z=1$ it is the desired $a=a_{r,T}$. By Cauchy's estimate, the $L^2$ truncation error at order $j$ is at most

$$
\frac{2\cdot 1.0001^{-j}}{.0001}.
$$

Thus $O(k)$ coefficients suffice for $k$ bits. The mass and $R_a(r)$ are computable to that accuracy by integration and Cauchy–Schwarz.

Each coefficient is a rational polynomial spline, obtained by addition, convolution, reflection and restriction to the fixed interval. To justify the bit count, expand the recurrence as trees of arity at most two. A term of index $j$ has at most $j$ internal operations from (27) and $j+1$ leaves, each a fixed spline or constant. Degrees are $O(j+1)$, as a convolution adds degrees plus one. Knots are signed sums of $O(j+1)$ of a fixed number of generators, namely the original knots together with $r,1$ and zero. Restriction inserts endpoints. There are polynomially many such sums. Store the coefficients of truncated powers, so the recurrence computes the whole sum directly without enumerating trees.

For a common denominator take a multiple $Q$ of all input denominators including those of the initial truncated powers and of 64. Its bit length is polynomial in the input length. A translation at a cutoff costs at most $Q^{O(j+1)}$ in denominator, by the binomial theorem, and the convolution of truncated powers costs a divisor of $(O(j+1))!$. Along every tree there are only $O(j+1)$ operations of these kinds. The corresponding products of these common denominators have polynomial bit length and clear the whole sum. The integer numerators have polynomial bit length too. Each step multiplies by binomial coefficients, powers of bounded knot differences and factorials of degree $O(j+1)$, and sums polynomially many terms. Even the fully expanded expression has at most exponentially many trees and at most $(j+2)^{O(j+1)}$ choices of terms per tree, which adds only polynomially many bits. The same bounds apply to final products for the mass and the correlation.

### 5.2 Finding the onset and the optimum

Let $\rho=|r-s(T)|\le3\cdot10^{-5}$. Uniformly for this range,

$$
\|a_{r,T}-p_T\|_2\le27\rho^{3/2}.
\tag{28}
$$

If $r<s$, insert $p_T$ in (26). Its residual is supported on $[r,s]$ and bounded by $6.51\rho$. Apply (4) at the midpoint. If $r>s$, omit $[s,r]$ from $p_T$. The omitted part has $L^2$ norm at most $6.51\rho^{3/2}$ and mass at most $6.51\rho^2/2$. The correlation changes by at most $2T$ times this mass. Apply (4) on $[r,1]$ and add the omitted part. Both yield (28).

Hence $|R_a(r)-R_p(r)|\le100\rho^{3/2}$. The quantity $T-R_a(r)$ has the sign of $r-s(T)$ and magnitude at least $4\rho$, by the crossing slope in Section 2.3. Bisection with absolute error bounds therefore finds $s(T)$ to $k$ bits in $O(k)$ evaluations to $O(k)$ bits. If the sign is undecided at a requested accuracy, the magnitude estimate itself localizes the root. Equation (28) then gives the mass.

Finally minimize $P(T)/\sqrt T$ on $J$. Its derivative is $F/(2T^{3/2})$. On an interval of length $l$ containing the minimizer, compare the values at the two trisection points to error $l^2/10000$ each. If their error intervals are disjoint discard the outer third with larger value. If they overlap retain the middle third. Indeed a minimizer outside the middle would imply a difference at least $l^2/(144\max_{T\in J} T^{3/2})$ by integrating (9). This procedure takes $O(k)$ stages with $O(k)$-bit parameters and accuracies, including a constant number of guard bits for the final bounded derivatives. The square root can itself be evaluated by bisection. This proves polynomial-time computability of (3).

## 6. A short certificate for 100 decimal places

This part gives a faster finite computation. The search used iteration on derivative jumps with floating-point choices of relaxation factors. The verification starts afresh from a list of integers, with no assumption that the search converged, or that the exact equations are analytic between any fixed collection of knots.

### 6.1 Reconstructing the two polynomials on each piece

The five entries of `jumps.json` are $M,S,U$ and two lists of length $n=110$. Set $r=S/M$ and $t=U/M$. They satisfy $0<r-s_0<10^{-12}$ and $|t-T_0|<10^{-12}$. The lists give the jumps of derivatives of orders $0,\ldots,n-1$ at $r$ for two splines $a,v$, scaled by $M$. Use $J^a_{x,k},J^v_{x,k}$ for the unscaled jumps at $x$. At 1 prescribe order-zero jumps $-t,-1$, all higher jumps zero. There are no interior order-zero jumps.

For $1\le k\le 2n-1$ compute at every $z=x-y>r$ the finite sums

$$
\begin{split}
L^a_{z,k}&=\sum_{x-y=z,\ i+j=k-1}(-1)^j J^a_{x,i}J^a_{y,j},\\
L^v_{z,k}&=\sum_{x-y=z,\ i+j=k-1}(-1)^j
(J^v_{x,i}J^a_{y,j}+J^a_{x,i}J^v_{y,j}).
\end{split}
$$

For $k<n$ round the two sums to the nearest multiple of $1/M$ to obtain the interior jumps. Use zero jumps for $k\ge n$ while retaining all those sums in the error test. Only smaller orders occur on the right, and all knots are multiples of $1/M$.

For either spline let its right and left representations on $[r,1]$ be

$$
a_R(w)=-\sum_{x>w,k} J^a_{x,k}\frac{(w-x)^k}{k!},
\qquad
a_L(w)=\sum_{x\le w,k} J^a_{x,k}\frac{(w-x)^k}{k!}.
$$

At 1 use the limit from below. Define $a=a_R,v=v_R$ on this interval, zero elsewhere. The two representations need not agree exactly. Their difference $a_L-a_R$ is a single polynomial. Bound it in sup norm by summing absolute values of its Taylor coefficients at $r$, as $|w-r|\le1$. Call the resulting bounds $j_a,j_v$.

In $\int a_R(y+w)a_L(y)\,dy$ for $w\ge r$, with the inputs zero off their interval, a pair of terms at $x,y_0$ contributes only for $w<x-y_0$. Integration of the powers over $[y_0,x-w]$ gives

$$
(-1)^j J^a_{x,i}J^a_{y_0,j}\frac{(w-(x-y_0))^{i+j+1}}{(i+j+1)!}.
$$

Consequently the uniform residual for $a+R_a-t$ on $[r,1]$ is bounded by

$$
\sum_{r<z<1,k}|J^a_{z,k}-L^a_{z,k}|\frac{(z-r)^k}{k!}
+\|a\|_\infty j_a .
$$

The analogous bound for $v+A_a v-1$ uses $J^v,L^v$ and adds $\|a\|_\infty j_v+\|v\|_\infty j_a$. The integrals are computed by integrating the right representations, e.g.

$$
\int a=-\sum_{x,k}(-1)^kJ^a_{x,k}\frac{(x-r)^{k+1}}{(k+1)!}.
$$

For the power weights the code starts at an integer $B=M2^{5n}$ and successively takes $w_k=\lfloor h w_{k-1}/k\rfloor$ with rational $0\le h\le1$. Thus $w_k\le B h^k/k!\le w_k+k$ by induction. Multiplication by a signed integer uses the absolute error $k$ times its absolute value. This accounts for all rounding in the checker. The rounded jumps themselves define the input splines exactly.

### 6.2 Checked inequalities and the lower bound

Let $\varepsilon=10^{-104}$ and $\lambda=10^{-60}$. With $m_a$ the checker's rational estimate of $\int a$, the finite tests give

$$
\begin{split}
&|a(r)|,\ \|a+R_a-t\|_{\infty,[r,1]},\ |m_a-\textstyle\int a|<\varepsilon,\\
&1.49<m_a<1.50,\quad \|a\|_\infty<9,\quad
\|a'\|_{\infty,(r,1)}<35,\quad \|v\|_\infty<17,\\
&\|v+A_a v-1\|_{\infty,[r,1]},\quad
|1+\textstyle\int a-2t\int v|<\lambda .
\end{split}
\tag{29}
$$

The derivative is bounded piecewise. To locate this spline relative to $p_0$, the code compares values at the 97 equally spaced points including the endpoints of $[r,1]$, with errors below $.0001$. The smooth pieces have $|a''|<150$ and the sum of absolute jumps in $a'$ in the interior is below $.001$. With mesh $h<1/96$, interpolation by chords has error at most $150h^2/8+.001h$ for $a$ and $6h/2$ for the 6-Lipschitz reference. The first estimate follows by subtracting the ramps for the derivative jumps and applying the ordinary interpolation error to the remainder. Continuity of $a$ inside the interval holds by construction. Since $0<r-s_0<10^{-12}$, we obtain

$$
\|a-p_0\|_\infty<.04
\tag{30}
$$

on the line, up to endpoint representatives.

Here is a **direct lower bound**, using just the reference polynomial checks and (29)–(30). The total variation of the zero extension of $a$ is below $38$ by the derivative estimate and the two endpoint values. That of $p_0$ is below 6. Differentiating the convolution difference with the derivative on the bounded variation factors yields

$$
\|(R_a-R_0)'\|_\infty\le .04(38+6)<3.2 .
$$

Hence $R_a$ is decreasing up to $.18$. We have $|R_a(r)-t|<2\varepsilon$, so $R_a\ge t-2\varepsilon$ below $r$, and $a\ge-3\varepsilon$ on $[r,.18]$ by (29). Beyond $.18$ to 1, positivity follows from (30). Put $a^+=a+3\varepsilon 1_{[r,1]}$. This nonnegative density satisfies $R_{a^+}\ge R_a-18\varepsilon^2$ since $a\ge-3\varepsilon$. Thus $\delta_0+a^+$ has height at least $t-3\varepsilon$ and mass at most $1+m_a+4\varepsilon$. The final rational check gives

$$
C_{1c}\ge\frac{t-3\varepsilon}{(1+m_a+4\varepsilon)^2}>\frac{m}{10^{100}} .
$$

This part alone does not require the neighborhood theorem.

### 6.3 Enclosing the local maximum

Compare $a$ with $a_{r,t}$ of (26). By (30) the midpoint has $L^2$ distance less than $.021$ from $p_0$, so the lower bound $.277-2\cdot.021>.2$ applies to the linearized equation. Thus $\|a-a_{r,t}\|_2\le5\varepsilon$, and by substitution and Cauchy–Schwarz the sup distance on $[r,1]$ is at most $21\varepsilon$. At $r$ this implies $|t-R_{a_{r,t}}(r)|\le22\varepsilon$. The onset estimate in Section 5 gives $|r-s(t)|\le6\varepsilon$. From (28) we obtain $\|a-p_t\|_2\le6\varepsilon$ and $|P(t)-(1+m_a)|\le7\varepsilon$.

To check the derivative, on the union of the two active intervals apply $I+A_{p_t}$ to $v-u_t$. On the intersection the result is bounded by $\lambda+2\cdot17\cdot6\varepsilon$. On the symmetric difference, length at most $6\varepsilon$, a bound of $120$ follows from the sup bounds on $v,u_t,p_t$. The $L^1$ inverse estimate in Section 2.2 gives $\|v-u_t\|_1<24\lambda$. Thus $|F(t)|<2\cdot10^{-58}$ by (29), and (9) yields $|t-T_*|\le4|F(t)|$. Integrating $C'=-F/P^3$ between these points gives

$$
0\le c_*-C(t)\le4|F(t)|^2<10^{-110}.
$$

The checker tests the upper bound $t/(1+m_a-10\varepsilon)^2+10^{-110}<(m+1)/10^{100}$. For the lower side use $C(t)\ge t/(1+m_a+7\varepsilon)^2$. The checker also compares this expression with $m/10^{100}$. This proves the claimed enclosure of (3).

### 6.4 A second lower certificate

The optional [ball-arithmetic check](direct.py) uses `python3 -I direct.py` with python-flint (tested with 0.9.0). It reads only the scale, the two parameters and the primal list in `jumps.json`. It defines a different rational spline by taking the interior jumps **without rounding** for $k<n$. It encloses this calculation with 640-bit Arb balls. The residual now cancels through order $n-1$ by construction. For each pair of knots, multiply the generating polynomials of derivative jumps, negating the odd coefficients of the second factor. The coefficient at index $k-1$ gives that pair's contribution to $L^a_{z,k}$. The checker sums absolute bounds from $k=n$ onward at distance $z-r$, checks the polynomial mismatch in the original coordinate, and uses the Bernstein coefficients on each of 119 pieces for the function, its derivative and its integral.

For this check alone write $a$ for the resulting right representation. With the same $\varepsilon$ as above it verifies

$$
-\varepsilon<a<2.56,\qquad a'>-.05,\qquad
|a(r)|<\varepsilon,\qquad
\|a+R_a-t\|_{\infty,[r,1]}<\varepsilon .
$$

Again the spline is continuous on $[r,1]$ with the derivative understood piecewise. It equals $t$ on $[1-r,1]$ by support of the interior jumps. To cover the gap take $0<z<r$. We have

$$
-R_a'(z)=a(r)a(r+z)+\int_r^{1-z} a'(x)a(x+z)\,dx .
$$

Replacing $a(x+z)$ by $a(x)$ in the integral gives $(t^2-a(r)^2)/2$. The loss in going back to $a(x+z)$ is at most $.05\int (a')_+ + 2.57\int (a')_-$, since $a(x+z)-a(x)\ge-.05$ and the range has length below $2.57$. The two derivative integrals on $[r,1]$ are below $2.62$ and $.05$ respectively. This proves $-R_a'(z)>0$ as $t>2.54$. Thus the measure $\delta_0+a+\varepsilon 1_{[r,1]}$ has height at least $t-3\varepsilon$. The final test uses the mass bound $1+\int a+\varepsilon$. This second proof of $C_{1c}>m/10^{100}$ needs neither the reference data nor any inverse estimate.

## Scope

The 100 places enclose the strict local maximum. The lower endpoint is a strict lower bound for the unrestricted constant. The [global upper certificates](certificates.md) make no use of the local theorem.

Research contribution by @MOAI-cloud using Codex (GPT-6).
