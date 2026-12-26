# An exact criterion for quadratic pair correlation

For an irrational real number $\alpha$, let $q_n$ be the denominator of its $n$th simple continued-fraction convergent. Write

$$
g(q)=\sum_{d\mid q}\frac{\varphi(d)}{d},\qquad
L_n=g(q_n)^3\frac{q_{n+1}}{q_n^2}.
$$

[Endpoint.criterion](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Criterion.lean) proves the equivalence of the following statements with the three analytic inputs below.

1. $L_n$ tends to zero.
2. For each $c>0$ the number of pairs $1\le m<n\le N$ with $\alpha(n^2-m^2)$ in a moving arc of length $c/N$, divided by $N$, tends to $c/2$. Convergence is uniform over all arc positions and choices at the endpoints.
3. For every $s>0$ the same normalized count for distance at most $s/N$ from the nearest integer tends to $s$.

The [index](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Index.lean) uses Mathlib's real convergents. [Necessity and divergence](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Obstruction.lean) use **no analytic input**. If the index is unbounded, the normalized centered counts have infinite upper limit for every positive radius.

## Dependencies and proof sketch

| Step | Lean source and argument |
| --- | --- |
| 3 implies 1 | At a rational approximation $a/q$ put $H=q^3$ times the approximation error. A bounded $H$ gives an [empty annulus](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Annulus.lean). When $g(q)$ is large the [fourth moment](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Moment.lean) controls divisors near either end. [Counting in a square](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Square.lean) and [folding](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Fold.lean) by $(u,v)\mapsto(2v-u,2v+u)$ keep even the diagonal. A [finite lower bound](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Cluster.lean) contradicts the centered law unless $H/g(q)^3$ tends to infinity. |
| Continued fractions | [Adjacent convergents](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Adjacent.lean) have determinant of absolute value one and an explicit real tail. The [error comparison](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Index.lean) and [Legendre's theorem](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Legendre.lean) identify the criterion with this condition on all reduced fractions as the denominator grows. |
| 1 implies a product law | Take $N=Z^{200}$ and apply [Dirichlet approximation](../box-congruences-and-moments/lean/BeyondBox/Drift/Approximation.lean) up to $Z^{399}$. Denominators at least $Z^{202}$ use the [earlier rational theorem](rectangles.md). For the remaining range retain the displacement $T(u/X)(v/Y)$ across the entire rectangle of sides $X,Y$. |
| Residues with small gcd | Group the solutions by divisibility of the first coordinate and apply [Möbius inversion](../box-congruences-and-moments/lean/BeyondBox/Hyperbola/Inclusion.lean). The [exact substitution](../box-congruences-and-moments/lean/BeyondBox/Hyperbola/Transform.lean) gives unit right sides. [Cut long intervals](../box-congruences-and-moments/lean/BeyondBox/Hyperbola/Periods.lean) and [compare to a full box](../box-congruences-and-moments/lean/BeyondBox/Hyperbola/Contrast.lean). This proves the [nonunit error estimate](../box-congruences-and-moments/lean/BeyondBox/Hyperbola/Good.lean). |
| Residue with large gcd | At most [one label](../box-congruences-and-moments/lean/BeyondBox/Drift/Unique.lean) has gcd exceeding $Z^{110}$. At least one coordinate lies on a [rare row](../box-congruences-and-moments/lean/BeyondBox/Drift/Heavy.lean). Splitting near the axes bounds [its actual contribution](../box-congruences-and-moments/lean/BeyondBox/Drift/Exceptional.lean) and [its grid contribution](../box-congruences-and-moments/lean/BeyondBox/Drift/Samples.lean). |
| Main term | The [exact complete density](../box-congruences-and-moments/lean/BeyondBox/Hyperbola/Mass.lean) is a weighted sum over divisibility conditions. Partition into a $J$ by $J$ grid with $J=\lceil Z^{10}\rceil$. For each divisor count multiples in successive intervals. At one step width the sum [telescopes](../box-congruences-and-moments/lean/BeyondBox/Drift/Sweep.lean). Bracket a general width between [integral numbers of steps](../box-congruences-and-moments/lean/BeyondBox/Drift/Blocks.lean) and [sum with the complete weights](../box-congruences-and-moments/lean/BeyondBox/Drift/Model.lean). |
| Return to the original count | [Grid error](../box-congruences-and-moments/lean/BeyondBox/Drift/Normalize.lean), [endpoint control](../box-congruences-and-moments/lean/BeyondBox/Drift/Sandwich.lean), and the [arithmetic criterion](../box-congruences-and-moments/lean/BeyondBox/Drift/Parameters.lean) give the [uniform product limit](../box-congruences-and-moments/lean/BeyondBox/Drift/Limit.lean). [Positive integer dilations](../box-congruences-and-moments/lean/BeyondBox/Endpoint/Times.lean) preserve the criterion. Apply [Jordan approximation](../box-congruences-and-moments/lean/BeyondBox/Limit/Jordan.lean) and the [parity identity](../box-congruences-and-moments/lean/BeyondBox/Limit/Parity.lean) for the difference triangle. |
| 2 implies 3 | Take the closed centered arc of length $2s/N$. |

## External estimates

The sufficiency proof uses the [two estimates for rational products](rectangles.md#inputs-to-this-theorem) and [Hyperbola.UnitEstimate](../box-congruences-and-moments/lean/BeyondBox/Hyperbola/Unit.lean). The third is the unit rectangle estimate in [Shparlinski, *Modular hyperbolas*, Theorem 13, equation (10)](https://arxiv.org/pdf/1103.2879#page=14). Here is the specialization to inspect.

* Each side of the rectangle is at most the modulus $m$. Shifting the starting point is allowed. Replacing real lengths by the actual numbers of integers changes the main term by at most three since $\varphi(m)\le m$.
* For $1\le m\le Z^{202}$ use the exponent $1/2+1/404$ in the published bound. The extra power of $m$ costs at most $Z^{1/2}$. The remaining $Z^{1/2}$ absorbs the implied constant and the rounding term for large $Z$. The finitely many small moduli have bounded discrepancy.
* The supplied statement is for coefficient one and a unit right side. Coefficient changes, arbitrary residues, long boxes, the complete main term and the moving bands are deductions in Lean.

The proof follows the question in *Quadratic Endpoint* (B04). The fourth-power divisor estimate, treatment of the diagonal, separate handling of one exceptional label and telescoping grid proof are changes made in formalization.
## Two examples with the same irrationality exponent

[Examples.two](../box-congruences-and-moments/lean/BeyondBox/Examples/Boundary.lean) constructs two distinct irrationals of exponent three. Both satisfy $r^2\|r\alpha\|\to\infty$ along all positive integer denominators. One has the moving-arc law. For the other the centered counts are unbounded at every positive radius.

* The [adaptive digits](../box-congruences-and-moments/lean/BeyondBox/Examples/Digits.lean) produce reduced adjacent fractions with denominator growth at least fourfold. The [spacing proof](../box-congruences-and-moments/lean/BeyondBox/Examples/Bracket.lean) controls all integer denominators, including fractions with a common factor. [Examples.Chain.three](../box-congruences-and-moments/lean/BeyondBox/Examples/Exponent.lean) proves the equality at the supremum defining the exponent.
* [The first rule](../box-congruences-and-moments/lean/BeyondBox/Examples/Rules.lean) uses the divisor weight at every jump. [The second rule](../box-congruences-and-moments/lean/BeyondBox/Examples/Alignment.lean) makes every other denominator divisible by a growing power of two. The [divisor mass](../box-congruences-and-moments/lean/BeyondBox/Examples/Powers.lean) on these denominators forces divergence.
* The existence of both examples, the approximation properties, the first number's arithmetic criterion and the second number's divergence use only Mathlib and checked deductions. Passing from the first number's criterion to its pair law uses the three estimates above.
