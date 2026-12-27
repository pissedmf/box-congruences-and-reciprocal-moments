# How often can the pair count deviate?

Let $C$ count $1\le m<n\le N$ with $\alpha(n^2-m^2)$ in $[u,u+p)$ modulo one. Write $P=\binom N2$ and $H(X)=\sum_{1\le i\le X}1/i$. Averages use Lebesgue measure on $[0,1)$. These finite inequalities hold for every $0\le p\le1$.

| Quantity | Checked bound |
| --- | --- |
| Mean | [Exactly $Pp$](../box-congruences-and-moments/lean/BeyondBox/Variance/Counts.lean) |
| Variance of $C$ | [At most $192pN^2H(N^2)^4$](../box-congruences-and-moments/lean/BeyondBox/Variance/Counts.lean) |
| Variance with single squares $n^2$ in place of differences | [At most $12pNH(N)$](../box-congruences-and-moments/lean/BeyondBox/Variance/Counts.lean) |
| Probability of deviation at least $\delta>0$ | [Two bounds, including a cutoff for repeated approximations](../box-congruences-and-moments/lean/BeyondBox/Truncation/Tail.lean) |

## Almost every coefficient

[MetricLaw and metric_and_ordered](../box-congruences-and-moments/lean/BeyondBox/MetricLaw/Uniform.lean) give a single set of full Lebesgue measure on which, simultaneously for all $\varepsilon>0$ and bounded intervals $J$ of positive length,

$$
\frac{C_N(\alpha,\lambda J)}{\binom N2\lambda}\longrightarrow |J|
\quad\text{uniformly for}\quad
\frac{(\log N)^{2+\varepsilon}}{N^2}\le\lambda\le
\frac{1}{32(1+\max_{x\in\overline J}|x|)}.
$$

Here the count uses positive differences $n^2-m^2$ with $m<n$. The theorem also gives the ordered law at every power $N^{-t}$ with $0<t<2$. It takes no external analytic input. For comparison see [Hille, Theorem 1.3](https://arxiv.org/pdf/2203.06266#page=4), which treats each fixed exponent below $(9-\sqrt{17})/4$. The expected count still grows throughout our range. We make no claim about a fixed multiple of $N^{-2}$.

## First estimate

1. Translating $\alpha$ by $j/w$ keeps the hit at $w$ unchanged. Averaging the hit at $v$ over these shifts and using the [rational grid](../box-congruences-and-moments/lean/BeyondBox/Variance/Grid.lean) gives the upper covariance bound $3p\gcd(w,v)/\max(w,v)$.
2. [Separate the denominator](../box-congruences-and-moments/lean/BeyondBox/Variance/Kernel.lean) using $\max(w,v)\ge\sqrt{wv}$. If the gcd is at most $Z$, charge its value to the sum of common divisors up to $Z$.
3. Write $w=(n-m)(n+m)$. Splitting $d$ over the factors and telescoping square roots gives [a bound of $8N\tau(d)/d$](../box-congruences-and-moments/lean/BeyondBox/Variance/GridWeight.lean) for the sum of $1/\sqrt w$ over the pairs with $d\mid w$. Two divisor expansions give [$\sum_{d\le Z}\tau(d)^2/d\le H(Z)^4$](../box-congruences-and-moments/lean/BeyondBox/Variance/Fourth.lean).

## A sharper estimate for narrow arcs

Keep a hit $w\alpha-k\in[u,u+p)$ only when $\gcd(w,k)\le R$, for a positive integer $R$. [The discarded mean](../box-congruences-and-moments/lean/BeyondBox/Truncation/Covariance.lean) is at most $pB$, where $B=(2NH(2N))^2/R$. Take an integer $Z\ge2N^2(|u|+p)$ and set

$$
A=192H(Z)^4+96H(2N)H(R)^4.
$$

Then [thin_bound](../box-congruences-and-moments/lean/BeyondBox/Truncation/Tail.lean) gives

$$
\Pr(|C-Pp|\ge\delta)
\le\frac{pN^2 A+2Pp^2B}{(\delta/2)^2}+\frac{pB}{\delta/2}.
$$

Here is the source of the single factor $H(2N)$ in the second summand of $A$.

* If $d=\gcd(w,v)>Z$, the [determinant of two hits](../box-congruences-and-moments/lean/BeyondBox/Truncation/Determinant.lean) is a multiple of $d$ smaller than $d$ in absolute value. Thus the reduced frequencies $w/d,v/d$ are both at most $R$.
* For each $d$, [a finite Hardy inequality](../box-congruences-and-moments/lean/BeyondBox/Energy/Hardy.lean) bounds the resulting quadratic form with entries $1/\max(e,f)$ by four times the squared norm. Its proof telescopes the quantity $(a_1+\dots+a_i)^2/i$.
* The sum over $d$ becomes [an equal-product count](../box-congruences-and-moments/lean/BeyondBox/Energy/Weight.lean) weighted by the number of divisors up to $R$. Order the two first factors, then write the products as $(ab)(cz)=(ac)(bz)$ with $c\le b$. Each of the four variables contributes at most one harmonic factor $H(R)$, and summing over $b$ costs $H(2N)$.

## Exceptional sets

For $0<t<2$, put $D=2t/(2+t)$. Outside a set of [zero measure for the gauge](../box-congruences-and-moments/lean/BeyondBox/Gauge/Null.lean) $r^D/(\log(1/r))^6$ near zero, the one-sided pair counts, divided by $N^2p$, tend to $1/2$ uniformly for $N^{-t}/K\le p\le1/4$, for every fixed $K>0$. This implies the [dimension upper bound](../box-congruences-and-moments/lean/BeyondBox/Gauge/Dimension.lean) $D$ and the [ordered interval law](../box-congruences-and-moments/lean/BeyondBox/Intervals/Ordered.lean).

1. [Perturb the coefficient](../box-congruences-and-moments/lean/BeyondBox/Gauge/Change.lean) by at most $\delta p/(8N^2)$. An excess persists in an enlarged interval, a deficit in a smaller one. Dividing the resulting measure bound by cell length gives a cover.
2. For $\gamma>1$ use the neighboring sample sizes $\lceil\gamma^j\rceil,\lceil\gamma^{j+1}\rceil$ and the widths $\gamma^{-i}$. [Summing over widths](../box-congruences-and-moments/lean/BeyondBox/Gauge/Mesh.lean) gives cost $O(j^{-2})$ at the critical exponent, since $t(2-D)=2D$.
3. [Borel–Cantelli](../box-congruences-and-moments/lean/BeyondBox/Spectrum/Checks.lean) applies to the finite-scale Hausdorff contents. [Interpolation](../box-congruences-and-moments/lean/BeyondBox/Spectrum/Interpolation.lean) uses positivity and the two neighboring grid sizes. A countable sequence of ratios tending to one handles all widths.
4. [Signed subtraction](../box-congruences-and-moments/lean/BeyondBox/Intervals/Primitive.lean) recovers a general interval from two intervals abutting zero. Smaller and larger intervals remove dependence on the endpoint convention.

## Why the logarithmic power is enough

At sample size $N\asymp\gamma^j$ and one-sided width $p$, use the ordinary estimate when $4pN^2\ge j^8$. Otherwise use $R=Z=j^8$ in the sharper estimate. At each fixed positive tolerance and for every $\sigma>0$, [the risk at a single point](../box-congruences-and-moments/lean/BeyondBox/MetricLaw/Risk.lean) is at most a constant times

$$
\frac{j^{1+\sigma}}{p\gamma^{2j}}+j^{-4}.
$$

Sum over the geometric widths with $1/p\le\gamma^{2j}/j^{2+2\sigma}$. [The result](../box-congruences-and-moments/lean/BeyondBox/MetricLaw/Series.lean) is summable in $j$. Taking $\sigma$ smaller than $\varepsilon/2$ absorbs fixed factors when passing to the final grid. The same interpolation as for the exceptional-set bound finishes the proof.

## Exact dimension at each threshold

Fix $0<t<2$. Put $\nu=1+2/t$ and $D=2/\nu$. For either the ordered law on all bounded intervals or its centered version, let $s_*$ be the supremum of the successful exponents in $(0,2)$ together with zero. [scale_spectrum](../box-congruences-and-moments/lean/BeyondBox/Obstruction/Dimension.lean) gives

$$
\dim_{\rm H}\{\text{failure at }t\}
=\dim_{\rm H}\{s_*=t\}=D.
$$

Both sets of coefficients with irrationality exponent $\nu$, success at **every** smaller positive exponent and failure at **every** larger exponent below two still have dimension $D$ when either outcome at $t$ is prescribed. In fact both statistics can be required to have the same outcome.

* **Upper bounds.** [The rank argument](../box-congruences-and-moments/lean/BeyondBox/Obstruction/Ranks.lean) places the level set inside the failure set for each $s$ strictly between $t$ and 2. Take $s$ down to $t$. No monotonicity of the pair law is necessary.
* **Obstruction.** For a reduced approximant with error at most $c q^{-\nu}$, $c=(4\cdot 10^\nu)^{-1}$, take $N=\lfloor(10q)^{1/t}\rfloor$. [The annulus](../box-congruences-and-moments/lean/BeyondBox/Obstruction/Annulus.lean) from $N^{-t}$ to $2N^{-t}$ is empty. Infinitely many such approximants contradict the two centered limits. This also [fixes the irrationality exponent](../box-congruences-and-moments/lean/BeyondBox/Obstruction/Type.lean) once the subcritical limits hold.
* **Lower bounds.** The sole external hypothesis here is [RationalTransfer](../box-congruences-and-moments/lean/BeyondBox/Obstruction/Transfer.lean), a rational-grid consequence of [Beresnevich and Velani, Theorem 2](https://arxiv.org/pdf/math/0412141#page=7). For $0<D<1$ and integer $k\ge0$, take $f(r)=r^D/(-\log r)^k$ near zero. Both gauge monotonicities hold near zero. If $f(r_q)\ge b/q^2$ eventually for $b>0$ and $r_q\to0$, apply the theorem with $f/b$. Dirichlet approximation gives full measure for the enlarged balls about reduced fractions. Restricting to $|a|\le q^2$ retains all sufficiently good approximants at each real point. The original limsup has positive $f$-measure in $(0,1)$ after removal of the rationals. Changing a fixed gauge factor or replacing radii with diameters preserves positivity.
* **Two outcomes.** [Lean verifies](../box-congruences-and-moments/lean/BeyondBox/Obstruction/Precision.lean) the hypotheses with $r_q=c q^{-\nu}(\log q)^{k/D}$. For $k=0$ the obstruction forces failure and the losses below $t$ are null. For $k=6$ the losses at $t$ itself are null for this gauge. The [intersection argument](../box-congruences-and-moments/lean/BeyondBox/Obstruction/Transition.lean) uses countably many controls at rational exponents to recover all smaller real exponents.
