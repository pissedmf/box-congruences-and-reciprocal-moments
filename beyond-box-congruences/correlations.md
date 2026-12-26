# A counterexample for higher correlations of dilated squares

[Rudnick, Sarnak and Zaharescu, p. 38](https://www.math.tau.ac.il/~rudnick/papers/rsz.pdf#page=2) ask whether two arithmetic conditions force Poissonian correlations of **every** order, as defined in their equation (1.5). [The Lean theorem](../box-congruences-and-moments/lean/BeyondBox/Avoid/Counterexample.lean) supplies a counterexample at order four. All orders at least five have unbounded upper limit for the indicated tests.

```lean
import BeyondBox.Avoid.Counterexample

open BeyondBox.Pairs.Correlation
#check Cantor.rsz
#print axioms Cantor.rsz
```

The statement has no unproved mathematical input. Its axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [simultaneous theorem](#ordinary-pairs-on-the-same-set) now gives the ordinary pair law and several scales without external estimates. A different theorem `Cantor.pair_and_fourth` gives the centered circular pair law for **every** coefficient in the offset family using the [two published inputs](rectangles.md).

## Matching the statement

| Published convention | Formal statement |
| --- | --- |
| Type $2+\varepsilon$ for every $\varepsilon>0$ | [Regular.power](../box-congruences-and-moments/lean/BeyondBox/Avoid/Type.lean) proves the inequality for all sufficiently large denominators, even without reducing the fraction. Scaling gives a positive uniform constant for the remaining denominators. |
| If $q=\widetilde q s^2$ with $\widetilde q$ squarefree, then $\log\widetilde q/\log q\to1$ along convergents | [Regular.convergents](../box-congruences-and-moments/lean/BeyondBox/Avoid/Convergents.lean) applies the stronger bound $s\le(\log q)^2$ to Mathlib's real continued-fraction convergents. The decomposition of $q$ is the one in [Appendix A](https://arxiv.org/pdf/math/0002139#page=19). |
| Symmetric, translation-invariant test with compact support modulo diagonal translations | [Test](../box-congruences-and-moments/lean/BeyondBox/Correlation/Test.lean) proves smoothness, permutation symmetry and invariance. Nonzero values require diameter below $6/1000$. |
| Sum over increasing ranks of $k$ observations, divided by $N$ | [Statistic](../box-congruences-and-moments/lean/BeyondBox/Correlation/Statistic.lean) sums over $k$-element subsets of the original indices. Sorting permutes these subsets, and symmetry removes the order within each subset. There is no wrap around the endpoints. |
| Poisson comparison integral | [Poisson](../box-congruences-and-moments/lean/BeyondBox/Correlation/Poisson.lean) pins the first coordinate to zero and integrates over the ordered cone in $k-1$ variables. Thus `poisson 3` is the comparison for order four. |

The [random-window formulation in Technau and Walker, Conjecture 1.2](https://arxiv.org/pdf/2005.01490#page=2) asks for convergence in distribution. A vanishing fraction of dense clusters can change high moments. The proof here leaves that question and the distribution of consecutive gaps open.

## Why the counterexample works

For $q=p^2$, take a coefficient in $[A/q+2/q^2,A/q+3/q^2]$. The offset puts the special fraction outside the $1/q^2$ test. Yet all multiples of $p$ up to $N=Lp$ have scaled fractional parts between zero and $3/1000$ when $(10L)^3\le p$. The [test](../box-congruences-and-moments/lean/BeyondBox/Correlation/Test.lean) equals one there. For the largest such $L$ one has $p\le(20L)^3$. Counting subsets gives

$$
R_4\ \ge\ \frac{\binom L4}{Lp}\ \ge\ \frac{1}{3\,200\,000}
\ >\ (6/1000)^3\ \ge\ I_4
$$

for sufficiently large $p$. [Excess](../box-congruences-and-moments/lean/BeyondBox/Correlation/Excess.lean) uses this coarse bound to avoid asymptotic rounding. [Unbounded](../box-congruences-and-moments/lean/BeyondBox/Correlation/Unbounded.lean) handles higher orders. The same construction with $q=p^d$ gives third-order excess for cubes and unbounded third correlations for each $d\ge4$.

## Constructing a coefficient

1. [Prime grids](../box-congruences-and-moments/lean/BeyondBox/Grids/Primes.lean) come from Mathlib's elementary Chebyshev estimates. For $P<p\le8P$, write $X=P^d$, $C=8^d$ and let $M$ count these primes. A parent has length $1/R$. Choose $P$ sufficiently large with $R^2\le\log P$.
2. [Prune near coincidences](../box-congruences-and-moments/lean/BeyondBox/Grids/Delete.lean). At fixed denominators every close encounter forces a small nonzero integer determinant. [The residue lemma](../box-congruences-and-moments/lean/BeyondBox/Grids/Residue.lean) bounds their number without a rounding term, including for nonunit multipliers. Keep equally many children per parent, each of length $1/(CX)^2$.
3. [Addresses](../box-congruences-and-moments/lean/BeyondBox/Cantor/Address.lean) in $[0,1)$ allocate equal mass to each child. Their nested intervals produce actual real coefficients. The [mesh estimate](../box-congruences-and-moments/lean/BeyondBox/Cantor/Mesh.lean) controls preimages of intervals using the full grids.
4. [Exclude bad approximations](../box-congruences-and-moments/lean/BeyondBox/Avoid/Estimate.lean). For $1/b^4\le w\le1/b^2$ the set of addresses within $w$ of any fraction of denominator $b$ has outer measure $O_d(\sqrt{\log b}\,bw)$. If $p^d$ divides a small $b$, [the offset](../box-congruences-and-moments/lean/BeyondBox/Avoid/Forbidden.lean) rules the event out. In the remaining cases use the nonzero determinant count or the mesh at the next level.
5. [Borel–Cantelli](../box-congruences-and-moments/lean/BeyondBox/Avoid/Summable.lean) applies to two dyadic error series, each bounded by a constant times $\sum n^{-3/2}$. Almost every address satisfies both inequalities, while every address has the required recurrence.

The construction and the distinction between high moments and local distributions come from the supplied higher-correlation manuscript and its cited predecessors. The Lean proof changes the scale choice, the test, the prime-counting argument and the implementation of the limiting measure.

## Size of the set

[Cantor.three_quarters](../box-congruences-and-moments/lean/BeyondBox/Dimension/Exact.lean) gives Hausdorff dimension exactly $3/4$ for the coefficients in $(0,1)$ satisfying both the stronger arithmetic condition and the offset recurrence. Every such coefficient is a counterexample. The formula for the analogous set in degree $d\ge2$ is $(d+1)/(2d)$. The dimension of **all** coefficients with fourth-order failure could be larger.

For the upper bound, [cover the recurrence](../box-congruences-and-moments/lean/BeyondBox/Dimension/Upper.lean) by $O(p^d)$ intervals of length $p^{-2d}$ per denominator base $p$. For the lower bound, take any smaller positive exponent $s$. At a radius between successive cell lengths there are two estimates. Above the fine grid spacing $1/X$, use the conditional mesh bound in one parent. Below $1/X$, [count the separated children](../box-congruences-and-moments/lean/BeyondBox/Dimension/Spacing.lean) and use the lower bound for the number of addresses per level. The scale choice absorbs logarithmic losses, giving [a bound by a constant times the radius to the power $s$](../box-congruences-and-moments/lean/BeyondBox/Dimension/Frost.lean). [Counting covers](../box-congruences-and-moments/lean/BeyondBox/Dimension/Distribution.lean) transfers this estimate to Hausdorff dimension even after any null family of addresses is discarded.

## Ordinary pairs on the same set

[The simultaneous result](../box-congruences-and-moments/lean/BeyondBox/Ordinary/Simultaneous.lean) gives a set of Hausdorff dimension $3/4$ with all the arithmetic and higher-correlation properties, the ordinary pair law for **every** admissible continuous test, and the centered circular pair asymptotic at every $s N^{-\sigma}$ with $s>0$ and $0<\sigma<6/5$. It takes no mathematical input. To inspect it, use

```lean
import BeyondBox.Ordinary.Simultaneous

open BeyondBox.Pairs.Spectrum
#check simultaneous_result
#check Ordinary.two
#print axioms simultaneous_result
```

The [exceptional-set estimate](metric.md#exceptional-sets) costs dimension at most $2\sigma/(2+\sigma)$, strictly less than $3/4$ for these exponents. [Transfer](../box-congruences-and-moments/lean/BeyondBox/Gauge/Transfer.lean) removes a countable family of null sets of addresses. [Endpoints](../box-congruences-and-moments/lean/BeyondBox/Intervals/Endpoints.lean) allows either endpoint convention.

A circular difference of size $s/N$ that crosses zero requires both observations to be near the cut. [The boundary estimate](../box-congruences-and-moments/lean/BeyondBox/Boundary/Removal.lean) bounds the exceptional dimension by $2/3$ for the assertion that the square of their count is $o(N)$. Thus discarding such differences has vanishing effect. The last step [approximates a continuous function by step functions](../box-congruences-and-moments/lean/BeyondBox/Ordinary/Approximate.lean) on the positive distance axis. For a symmetric translation-invariant test on two points only the restriction $f(0,y)$ for $y\ge0$ matters.

## The exact-congruence mechanism

[Multiplicity.dimension and with_pair_laws](../box-congruences-and-moments/lean/BeyondBox/Mechanism/Exact.lean) give the matching upper and lower bound $3/4$ for the following larger set in $[0,1]$. Infinitely many $N$ admit a fraction $a/q$ within $B/N^3$ and at least $cN$ **ordered** quadruples of distinct indices in $[1,N]$ with congruent squares modulo $q$, for fixed positive $B,c$. The dimension is unchanged on imposing the arithmetic restriction and the two pair laws.

Here is a short route to the upper bound discovered in the formalization. For a nonzero difference, each multiple of $q$ up to $N^2$ allows at most twice its divisor count in ordered pairs. Put $A=\max_{1\le w\le N^2}\tau(w)$ and let $g$ be largest with $g^2\mid q$. Given one index $i$, another index $j$ admits a split $q=de$ with $d\mid j-i$ and $e\mid j+i$. For a fixed split, all solutions agree modulo $\operatorname{lcm}(d,e)\ge q/g$. [Together these bounds](../box-congruences-and-moments/lean/BeyondBox/Mechanism/Quadruples.lean) give

$$
T(N,q)\le 2N^2 A q^{-1}\big(A(2Ng/q+3)\big)^2.
$$

Write $q=g^2m$. [The divisor estimate from Box](../box-congruences-and-moments/lean/BoxMoments/Widths/Loss.lean) yields $g^4m^3\ll_{c,\varepsilon}N^{3+\varepsilon}$ if $T\ge cN$. For $r>3/4$ the [double sum](../box-congruences-and-moments/lean/BeyondBox/Mechanism/Series.lean) of $g^{2-4r}m^{1-3r}$ converges. This bounds the number of fractions per dyadic band and gives summable covering costs above dimension $3/4$. The lower bound uses four disjoint blocks of multiples of $p$ in the offset family.
