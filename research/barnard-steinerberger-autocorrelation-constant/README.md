# The Barnard–Steinerberger constant via finite Fourier moments

[The question](https://lefttosolve.com/p/barnard-steinerberger-autocorrelation-constant/) asks for the least $C=C_{1c}$ such that every nonnegative integrable $f$ on $\mathbb R$ satisfies

$$
\min_{0\le t\le 1}\int_{\mathbb R} f(x)f(x+t)\,dx
\ \le\ C \left(\int_{\mathbb R} f(x)\,dx\right)^2 .
$$

This note gives an exact convergent expression for $C$ and a separate, computer-assisted evaluation

$$
\boxed{0.4103781<C<0.410395}.
$$

In particular, $C$ rounds to **0.4104**. The upper bound comes from simultaneous constraints on the phases and magnitudes of 96 Fourier coefficients. A faster 64-frequency run gives $C<0.410420$, enough for the same rounding. The lower endpoint uses two polynomials of degree seven and a constant piece. The [bounds tracker](https://github.com/teorth/optimizationproblems/blob/cd6dc4e0180b9adc892092a295fad7ea0419ba33/constants/1c.md) lists a much more precise lower construction and an upper bound of $0.4107533$.

A [second note](local.md) gives a stronger strict lower bound from a one-atom construction. Its height $c_*$ is a strict local maximum among probability measures up to translation, with a polynomial-time algorithm for evaluating **that local value**. Two further checks give a 100-place lower endpoint. The local theorem alone leaves the identity $C_{1c}=c_*$ undecided.

An independent calculation checks both sides of the following interval entirely in Lean, including the integer arithmetic.

$$
\boxed{0.410378195722515456<C<0.41075}.
$$

## Verification scope

* [Fourier.lean](Fourier.lean) proves the exact formulas below, the error bounds and their equivalence to the original sharp inequality. It also proves that infeasibility at a single Fourier truncation gives a strict upper bound.
* [Lower.lean](Lower.lean) proves $0.410378195722515456<C_{1c}$ using [a single spline](lower.md). The optional [Hundred.lean](Hundred.lean) proves the sharper strict lower endpoint with 100 decimal places. Both proofs include the numerical instances.
* [Sectors.lean](Sectors.lean) and [Upper.lean](Upper.lean) prove $C_{1c}<0.41075$. [A proof using 20 frequencies](upper.md) explains the angular subdivision and the 711 polynomial squares.
* [Bounds.lean](Bounds.lean) combines the two numerical proofs and relates them to both formulations of the problem. Its result applies directly to any least upper bound of the normalized attainable heights.
* [The numerical argument](certificates.md) and its checkers establish the tighter upper bound $C<0.410395$ and the short lower witness. These computations are outside Lean. The checkers validate the entire partition of the search space, including regions far from the lower construction.
* [The local argument](local.md) includes an independent proof of its lower bound without the local theorem. It uses [integer checks](local_check.py) and a second [ball-arithmetic calculation](direct.py). This argument is also outside Lean.

## A formula in integers

Fix $p\ge 3$ and put

$$
k=2^p,\quad d=\min(k,192p^2),\quad n=32pk,\quad
m=32p(k-1),\quad M=(d+1)n,\quad B=Mk .
$$

Extend every word $b=(b_0,\ldots,b_{M-1})$ by zeros. Define the rational number

$$
I_p=\frac{m}{B^2}
\max_{\substack{b_i\in\{0,\ldots,B\}\\ \sum b_i\le B}}
\min_{0\le j\le m}
\sum_{i=0}^{M-1}b_i b_{i+j}.
$$

Then

$$
\boxed{\displaystyle C=\lim_{p\to\infty} I_p,\qquad
I_p\le C\le I_p+\frac7{2^{p+1}}.}
$$

Equivalently, $C=I_3+\sum_{p\ge3}(I_{p+1}-I_p)$, with absolute convergence by the stated bound. This requires only finitely many integer operations and one division per truncation. For an error $\epsilon$, the word length is $O(\epsilon^{-1}\log^3(1/\epsilon))$. The error and length estimates concern the discretization. Exhaustive enumeration is exponential in the length. An elementary closed form and a polynomial-time method for evaluating the global optima remain open.

A smaller error $5/(2k)$ holds for the continuous relaxation $A_p$ in which one substitutes real weights $x_i\ge0$, $\sum x_i\le1$ for $b_i/B$. The practical evaluation uses a different feature of the proof. Any single Fourier test below can give an upper bound, so there is no need to enumerate the words to check the four decimal places.

## Reproducing the results

The following commands use Python 3.10 or later and a C++20 compiler. The first run verifies the four-place rounding with the standard library. The second tightens the upper bound to $0.410395$ and uses NumPy, SciPy and the double-precision FFTW3 library to find the separators. The third command replays that certificate using the Python standard library alone.

```sh
python3 -I run.py -j 4
python3 -I run.py --strong -j 6 --keep strong.tree
python3 -I check.py --strong -j 4 strong.tree
```

Run these commands in this directory. Each `run.py` invocation checks the short lower witness, builds the search, writes the certificates to a temporary directory and runs the integer verifier. The optional `--keep` argument saves the checked stream to a new file. `CXX` selects the compiler. See [certificates.md](certificates.md) for reproduction times, the independent Arb verifier and the format.

For the high-precision lower bound and the finite estimates in the local argument run the first command below. The optional second command requires python-flint and uses a different rational spline for the lower bound alone.

```sh
python3 -I local_check.py
python3 -I direct.py
```

For Lean, use the repository's [verification instructions](../../VERIFY.md) to prepare the pinned formal-conjectures checkout. From that checkout set `src` to the absolute path of this directory and run

```sh
export PATH="$(lake env lean --print-prefix)/bin:$PATH"
export LEAN_PATH="$src:$(lake env printenv LEAN_PATH)"
cd "$src"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o Fourier.olean Fourier.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o Lower.olean Lower.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o Sectors.olean Sectors.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o Upper.olean Upper.lean
```

`Fourier.lean` imports only Mathlib. `Lower.lean` and `Sectors.lean` import `Fourier`. `Upper.lean` imports `Sectors`. The version used here is [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1. All results are in `BarnardSteinerberger`.

To check the optional 100-place lower bound and combine it with the upper bound after building `Lower.olean` and `Upper.olean`, run the following commands separately. The large integer calculation benefits from a larger stack. On the reference machine the numerical step took about two minutes with a peak resident size of about 16 GiB including mapped imports.

~~~sh
ulimit -s 262144
lean -s 262144 -DautoImplicit=false -DrelaxedAutoImplicit=false -o Hundred.olean Hundred.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false Bounds.lean
~~~

| Lean declaration | Mathematical content |
| --- | --- |
| `corr_minimum`, `sharp_constant` | Existence of the minimum and the least constant for all nonnegative $L^1$ functions |
| `toe_measure`, `feasible_iff_psd` | The truncated moment theorem and equivalence of the two test formulations |
| `matrix_main`, `exclusion` | Exact Fourier formula, finite maxima and the strict upper test |
| `algebraic_main` | Absolutely convergent series of algebraic optimizations |
| `repair`, `fast_main` | Localizing the weights and the bound for $A_p$ |
| `best`, `rational`, `integer_main` | Finite integer maximization, rational terms and their convergence |
| `Witness.one_atom`, `Witness.check_sound`, `Witness.lower_bound` | A measure criterion, a verified spline checker and its numerical lower bound |
| `Witness.Packed.approve_sound`, `Witness.Packed.high_precision` | Verification of the larger spline and its strict 100-place lower bound |
| `Sectors.exclusion_test`, `Sectors.upper_bound` | A verified upper-bound checker and its 20-frequency application |
| `certified_bounds`, `bounds_of_lub`, `attainable_above` | Strict bounds on the sharp constant and existence of a normalized density above the lower endpoint |

## Proof

### 1. Normalization and the minimum

Write $R_f(t)=\int f(x)f(x+t)\,dx$, allowing $+\infty$. Changes to $f$ on a null set leave every such integral unchanged, since each fixed translate of a null set is null. For $f\ge0$ in $L^1$, each truncation $\min(f,N)$ belongs to $L^2$. Its autocorrelation is continuous by continuity of translations in $L^2$. Monotone convergence makes $R_f$ lower semicontinuous. It is even and has integral $\|f\|_1^2$ by Tonelli. The minimum over $[0,1]$ is therefore attained and finite.

The zero function contributes no restriction. Dividing every other function by its mass identifies $C$ with the supremum of all $c\ge0$ attainable by a probability density with $R_f(t)\ge c$ for $|t|\le1$. In particular $C\le1/2$.

### 2. Two finite moment tests

For $L>0$, set $e_j(x)=\exp(2\pi i j x/L)$ and $b_j(L)=2\operatorname{sinc}(2\pi j/L)$, with $\operatorname{sinc}(u)=\sin(u)/u$ and value 1 at zero. Write $T_N(u)=(u_{j-i})_{0\le i,j\le N}$. Define $U(L,N)$ as the largest $0\le c\le1/2$ for which complex numbers $z_{-N},\ldots,z_N$ satisfy

$$
z_0=1,\qquad T_N(z)\succeq0,\qquad
T_N\big((|z_j|^2-c b_j(L))_j\big)\succeq0.
$$

The first matrix forces Hermitian symmetry and $|z_j|\le1$. The feasible set is compact and nonempty. The second matrix depends quadratically on the unknowns.

Positive semidefiniteness of $T_N(u)$ is equivalent to $u_j=\int e_j\,d\mu$ for a finite nonnegative measure on the circle. Indeed, take Gram vectors $v_0,\ldots,v_N$. Sending $v_i$ to $v_{i+1}$ for $i<N$ preserves the Gram matrix and hence gives an isometry of the two spans, even in the singular case. Extend this to a unitary on the ambient finite-dimensional space. Its spectral measure at $v_0$ gives the required moments. The converse follows by integrating a squared modulus.

For an attainable $c$, take $z_j=\int e_j f$. The second sequence consists of the moments of the nonnegative measure $(R_f(t)-c\,1_{[-1,1]}(t))\,dt$ pushed to the circle. This proves $C\le U(L,N)$. A smaller nonnegative $c$ preserves feasibility by adding a positive multiple of the box moment matrix. Thus infeasibility at $c$ implies $C\le U(L,N)<c$.

### 3. From finitely many moments back to the line

Assume the two tests hold. Let $\mu,\rho$ represent the two sequences. For a nonnegative trigonometric polynomial $K$ of degree at most $N$ and integral one over a period, let $F=K*\mu$. Use ordinary Lebesgue measure per period, with no factor $1/L$. Fourier multiplication, or expansion of the finite sums, gives

$$
R_F(t)=\int_{-1}^{1} c R_K(t-u)\,du + (R_K*\rho)(t),
$$

where the correlations on this line are periodic. Only the prescribed moments enter this identity. If $K$ has mass at least $w$ in $[-\delta,\delta]$ with $2\delta<1$ and $L>2$, then $R_K$ has mass at least $w^2$ in $[-2\delta,2\delta]$. Hence $R_F(t)\ge c w^2$ for $|t|\le1-2\delta$.

For integer $L$, cut at the beginning of a unit strip of $F$-mass at most $1/L$. Take the full period followed by another copy of this strip, setting the function to zero elsewhere. Every positive lag up to one retains the full periodic contribution. The mass is at most $1+1/L$. If a function has mass $P$ and correlation at least $h$ on $[-r,r]$, the density $r f(rx)/P$ attains $rh/P^2$. Consequently

$$
C\ \ge\ \frac{(1-2\delta)w^2}{(1+1/L)^2}\,U(L,N).
$$

For $k=2^p$ take $\delta=1/(2k)$ and a dyadic $D$ with $8Lk\le D\le8k^2$. Normalize the kernel

$$
K_0(x)=\left|\frac{\sin(D\pi x/L)}{D\sin(\pi x/L)}\right|^{2p},
\qquad N=p(D-1).
$$

The quotient has its continuous interpretation at zeros. Its even power is a trigonometric polynomial of the stated degree by the geometric sum. On $|x|\le L/(2D)$ it is at least $4^{-p}$, by $2u/\pi\le\sin u\le u$ on $[0,\pi/2]$. On $\delta\le |x|\le L/2$ it is at most $64^{-p}$. Thus the fraction of mass lost is at most $D/16^p\le8/k^2\le1/k$.

Taking $L=k$ and $D=8k^2$ gives $C\le U(k,p(8k^2-1))\le C+5/(2k)$, since $1-(1-u)^3/(1+u)^2\le5u$ for $0\le u\le1$. In particular

$$
\boxed{C=\inf_{\substack{L\in\mathbb Q,\ L>2\\N\ge0}} U(L,N)}.
$$

### 4. A series with algebraic data

The sinc factors in $U$ can be replaced by algebraic numbers with a controlled change in the optimum. Let $x_0=-2$ and $x_{i+1}=\sqrt{2+x_i}$. For a fixed $p$ set $S_0=0$, $S_1=1$ and $S_{j+2}=x_p S_{j+1}-S_j$. Define

$$
B_0=2,\qquad B_j=S_{2|j|}/|j|\quad (j\ne0).
$$

Write $W_p$ for the same maximum as $U=U(k,p(8k^2-1))$ with $B_j$ in place of $b_j(k)$. Put $\theta=\pi/k$ and $\alpha=\operatorname{sinc}\theta$. The half-angle identity gives $x_p=2\cos\theta$ and $S_j=\sin(j\theta)/\sin\theta$. Thus $b_j(k)=\alpha B_j$ **off the diagonal**.

* From the original test, replace $c$ by $\alpha c$ in the algebraic test, leaving $z$ fixed. The second matrix gains $2(1-\alpha)c$ times the identity.
* From the algebraic test, multiply the nonzero-index $z_j$ by $\sqrt\alpha$ and keep $c$ fixed. The first matrix becomes a convex combination with the identity. The original second matrix for the new moments equals $\alpha$ times the algebraic second matrix plus $(1-\alpha)(1-2c)$ times the identity.

Hence $\alpha U\le W_p\le U$. Since $\alpha\ge1-3/k^2$ and $U\le 1/2$, we get

$$
W_p-\frac5{2k}\le C\le W_p+\frac3{2k^2},\qquad
C=W_3+\sum_{p=3}^{\infty}(W_{p+1}-W_p).
$$

The geometric estimate implies absolute convergence. This is the expression called `series` in the formalization.

### 5. Sampling and repairing the ends

For the lower inequality $A_p\le C$, give the interval $[i/m,(i+1)/m)$ height $m x_i$. At lag $j/m$ the correlation equals $m\sum_i x_i x_{i+j}$. It interpolates linearly on each gap between successive grid lags. The mass is at most one, so normalizing can only help when the score is positive.

For the converse, start with any attainable $c$. Apply the kernel construction with $L=d$ and $D$ the least power of two at least $8dk$. We have $D\le8k^2$ and $2N<dn$. The function $F$ has degree at most $N$. The product $F(x)F(x+t)$ has degree at most $2N$. Averaging over a full set of $dn$ equally spaced samples is therefore exact for both, since a nonconstant character of degree less than $dn$ sums to zero there.

Start the samples at an integer $u$ chosen so that the first block of $n$ samples has least mass among the $d$ blocks. Put $a_i=F(u+i/n)/n$ for $0\le i<(d+1)n$. This includes a second copy of the first block. The masses $q_i$ of the first $d$ blocks sum to one. For each $0\le j\le m$ we have

$$
\sum_i a_i a_{i+j}\ge R_F(j/n)/n\ge c(1-1/k)^2/n .
$$

Indeed the first $dn$ terms already give the periodic quadrature exactly. The total mass of the word is $1+q_0$.

If $q_0\le1/k$ the word is short and light enough. This always occurs when $d=k$. Otherwise $d=192p^2$ and every block has mass above $2^{-p}$. The following modification preserves all the short-lag lower bounds.

1. For $b=0,\ldots,96p-1$ start at block $2pb+p$. Move to a neighbor whenever its mass is more than twice that of the current block. Fewer than $p$ moves are possible. The final index lies strictly between $2pb$ and $2p(b+1)$ and both neighbors have mass at most twice its mass.
2. These $96p$ distinct final blocks lie in $p$ dyadic mass classes $(u/2,u]$. Select at least 96 from a common class. Their total mass $S$ is at least $48u$, and $q_0\le u$.
3. Erase those blocks. Let $h_j$ be the decrease of $\sum_i a_i a_{i+j}$ for $0\le j\le n$. Every erased entry has at most $5u$ mass within distance $n$, since that neighborhood meets only its block and its two neighbors. Charging either end of each lost pair gives $\sum_{j=0}^n h_j\le10uS$.
4. Add $S/2$ at index zero and $2h_j/S$ at each index $j=0,\ldots,n$. Just the interactions with the first addition recover at least $h_j$ at each lag, including zero. The new mass is at most $1+u-S+S/2+20u\le1$.

In both cases divide the resulting word by $1+1/k$. Since $m/n=1-1/k$, this gives $A_p\ge c(1-1/k)^3/(1+1/k)^2$. Take the supremum in $c$ to obtain $A_p\le C\le A_p+5/(2k)$.

Finally take an optimizer $x$ for $A_p$, which exists by compactness, and put $b_i=\lceil M(k-1)x_i\rceil$. Its sum is at most $M(k-1)+M=B$. Every product of two normalized entries retains at least a factor $(1-1/k)^2$. Thus $(1-1/k)^2 A_p\le I_p\le A_p$. Since $A_p\le1/2$, rounding costs at most $1/k$. This proves the claimed integer formula.

## Context and credit

Research contribution from @MOAI-cloud using Codex (GPT-6). The question comes from [Barnard and Steinerberger](https://arxiv.org/abs/1903.08731). See also [Madrid and Ramos](https://arxiv.org/abs/2003.06962), [Kravitz on generalized difference sets](https://arxiv.org/abs/2004.06611) and [Georgiev, Gómez-Serrano, Tao and Wagner, §6.6](https://arxiv.org/abs/2511.02864).

The merged [submission by @asieke](https://github.com/lefttosolve2/open-math-agents/pull/371875) also gives an effective series, using cyclic arrays. The argument here was developed separately. It uses two truncated moment matrices, exact quadrature and the block removal and repair argument. This research directory leaves the problem's formal statement and proof slots untouched.

The numerical method uses the doubled circle studied by [Seelman](https://github.com/Aspect5/teorth-certificates/blob/d8a4994157dad6bcf79aab190815129fef6f3cca/c1c-double-period-note/double_period_c1c.pdf) and others, including the [certificate by Coleman](https://github.com/c1theo/c1c-barnard-steinerberger-certificate/tree/b999b05a34e2d0ba9988fd55ed20e4899881ff82). For the one-spike family see [SeanSagait](https://github.com/SeanSagait/c1c-autocorrelation-certificate) and the [high-precision construction by Yamaguchi](https://github.com/copull-ai/proofs/tree/48888a0d209e351c619f125962f9de94eb2481d4/certificates/autocorrelation). The short witness here is included to make the four-place evaluation self-contained. No optimality assumption about a spike, support, or shape enters the upper proof.
