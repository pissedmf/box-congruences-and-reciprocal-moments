# How often can the pair count deviate?

Let $C$ count $1\le m<n\le N$ with $\alpha(n^2-m^2)$ in $[u,u+p)$ modulo one. Write $P=\binom N2$ and $H(X)=\sum_{1\le i\le X}1/i$. Averages use Lebesgue measure on $[0,1)$. These finite inequalities hold for every $0\le p\le1$.

| Quantity | Checked bound |
| --- | --- |
| Mean | [Exactly $Pp$](../box-congruences-and-moments/lean/BeyondBox/Variance/Counts.lean) |
| Variance of $C$ | [At most $192pN^2H(N^2)^4$](../box-congruences-and-moments/lean/BeyondBox/Variance/Counts.lean) |
| Variance with single squares $n^2$ in place of differences | [At most $12pNH(N)$](../box-congruences-and-moments/lean/BeyondBox/Variance/Counts.lean) |
| Probability of deviation at least $\delta>0$ | [Two bounds, including a cutoff for repeated approximations](../box-congruences-and-moments/lean/BeyondBox/Truncation/Tail.lean) |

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
