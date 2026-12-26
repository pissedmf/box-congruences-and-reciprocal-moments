# Shrinking windows and consecutive targets

Write $J=\log\log N$. Fix $\rho>0$ and let $1\le H\le(\log N)^{1/2-\rho}$. The arc length is $c/(HN)$ and the normalizing factor is $H/N$. The bounds hold uniformly in $H$, the center and the choice of endpoints. In Lean, the names below lie under `BeyondBox.Pairs`.

| Result | Lean entry |
| --- | --- |
| Product count on a fixed Jordan region of area $V$ for $(a,q)=1$ and $N^{1+\delta}\le q\le N^{2-\delta}$. The limit is $cV$. | [Thin.product](../box-congruences-and-moments/lean/BeyondBox/Windows/Jordan.lean) |
| Quadratic differences for irrational $\alpha$ of irrationality exponent below three. The limit on $1\le i<j\le N$ is $c/2$. | [Thin.quadratic](../box-congruences-and-moments/lean/BeyondBox/Windows/Quadratic.lean) |
| In particular, for each $s>0$, all sufficiently large $N$ admit a difference at distance less than $s/(HN)$ from an integer. | [Thin.centered and Thin.minimum](../box-congruences-and-moments/lean/BeyondBox/Windows/Gap.lean) |
| Consecutive target asymptotic with relative error tending to zero. | [Targets.consecutive](../box-congruences-and-moments/lean/BeyondBox/Targets/Consecutive.lean) |

For the last statement fix $0<\rho<1/2$, $\delta,\eta>0$, $M\asymp N$, $q\le N^{2-\delta}$ and $(a,q)=1$. For every integer $z$ and $K\ge\max(N^\eta,q/(N(\log N)^{1/2-\rho}))$ the count of triples

$$
1\le u\le M,\quad 1\le v\le N,\quad 1\le t\le K,\qquad auv\equiv z+t\pmod q
$$

is asymptotic to $KMN/q$. This counts repeated target residues with their full multiplicity. The proof works on a somewhat wider range of $\rho$ than the source draft.

## Published inputs

The argument uses the two estimates [described for fixed windows](rectangles.md), plus the ordinary integer estimate [Thin.Shiu](../box-congruences-and-moments/lean/BeyondBox/Thin/Shiu.lean). For nonnegative $f\le\tau$ with $f(1)=1$ and $f(mn)\le f(m)f(n)$ on coprime factors, it requires the upper bound

$$
\sum_{n\le Y} f(n) \ll Y(\log Y)^{a-1}
\exp\left(\sum_{p\le Y}\frac{f(p)-a}{p}\right),\qquad a\in\{1,2\},\quad Y\ge2.
$$

See [Nair and Tenenbaum, *Short sums of certain arithmetic functions*, introduction, observations (a)–(c)](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf#page=1) for Shiu's uniformity when the modulus is one. Here $\tau(p^j)=j+1\le 2^j$ and the ordinary divisor bound is uniform in $f$. To pass from intervals to this form, sum over dyadic intervals above $\sqrt Y$ and use the upper endpoint $Y$ in the nonnegative prime sum. The part below $\sqrt Y$ is $O(\sqrt Y\log Y)$, absorbed by $Y/\log Y$. Mertens' estimate gives both normalizations. The only weight needed in the separate divisor estimate on a siftable sequence is the fixed function $\tau$.

## How the comparison works

1. [Control exceptional rows](../box-congruences-and-moments/lean/BeyondBox/Thin/Rows.lean). With $0<e\le\min(\delta,\rho)/128$, the total discrepancy on a subset $S$ of rows is at most $8\exp(k)|S|+O(J^2(N/H)\exp(-ek))$ under the side and threshold conditions in the file. This handles the long rectangle directly.
2. [Shorten one coordinate](../box-congruences-and-moments/lean/BeyondBox/Thin/Shorten.lean). An eligible prime has logarithm in $[100J/e,\exp((1-4e)J))$. Move the least eligible prime from one coordinate to the other. The remaining factor avoids all earlier intervals. Retaining that condition makes the sum over intervals inexpensive.
3. [Choose the class](../box-congruences-and-moments/lean/BeyondBox/Adaptive/Cutoffs.lean). Use the later of the two first eligible primes. Redistributing the primes in the 9,998 higher intervals leaves this choice unchanged. [Bound rejections](../box-congruences-and-moments/lean/BeyondBox/Adaptive/Total.lean) and [apply divisor smoothing](../box-congruences-and-moments/lean/BeyondBox/Adaptive/Variation.lean) separately on each class.
4. [Compare the two rectangles](../box-congruences-and-moments/lean/BeyondBox/Strips/Comparison.lean). On the product cutoff the sum of two smooth steps minus one lies between the rectangle and a small enlargement. Shift the logarithmic sides by opposite integers of size $J/2$. The changes telescope into translates of one compactly supported smooth function. The accumulated error is $o(N/H)$. [Squeezing](../box-congruences-and-moments/lean/BeyondBox/Strips/Rational.lean) removes the enlargement.
5. [Transfer to irrational rotations](../box-congruences-and-moments/lean/BeyondBox/Windows/Irrational.lean) and apply the earlier difference-of-squares bijection. These steps use the exponent below three. The exact criterion for the fixed scale does not assert the shrinking-window law at exponent three.

## Two ways to count a block

Put $\theta=\min(\delta,1/8,\eta/8)$. For $q\ge N^{1+\theta}$, [partition the lifted interval](../box-congruences-and-moments/lean/BeyondBox/Targets/Partition.lean) into $\lfloor KN(\log N)^{1/2-\rho}/q\rfloor$ equal pieces. [Telescoping ceilings](../box-congruences-and-moments/lean/BeyondBox/Targets/Lifts.lean) keep track of all complete turns. The moving aspect ratio is [squeezed on a fixed finite grid](../box-congruences-and-moments/lean/BeyondBox/Targets/Uniform.lean).

For smaller moduli the [Fourier expansion](../box-congruences-and-moments/lean/BeyondBox/Targets/Expansion.lean) uses the standard character of `ZMod q` from Mathlib. For a frequency $h$, each occupied residue of $ahu$ is divisible by $d=(q,h)$ and occurs at most $(M/q+1)d$ times by the earlier [row-period lemma](../box-congruences-and-moments/lean/BeyondBox/Hyperbola/Full.lean). [Summing geometric bounds](../box-congruences-and-moments/lean/BeyondBox/Targets/Weights.lean) gives, with $L=4\log(1+q)$ and triple count $T$,

$$
|qT-KMN|\le (M/q+1)(N\tau(q)+qL)qL .
$$

[The small-modulus proof](../box-congruences-and-moments/lean/BeyondBox/Targets/Short.lean) uses no external estimate. The endpoint $H=\sqrt{\log N}$ remains open in this argument.
