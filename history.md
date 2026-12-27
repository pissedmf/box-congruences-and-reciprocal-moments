# Project history

Dates record work in this repository and its predecessor. They indicate when results were checked or added to the project. Priority in the literature and independent mathematical review are separate questions.

Aditya Bhattad supplied the manuscripts and directed the project. He credits **6.3 Astra** with the primary research. **OpenAI Codex (GPT-6)** integrated and revised the exposition, wrote the Lean proofs and checks, and developed several alternative arguments during formalization.

## 27 December 2026 · Moving targets and the smallest gaps

Fixing an irrational coefficient and varying the center gives a [simultaneous rate for both lists](beyond-box-congruences/targets.md). At exponent two and scale $11/10$ the exceptional dimension is at most $2/11$, and the absolute error for almost every center is $O(N^{9/20+\varepsilon})$. Separate arguments yield uniform convergence and the all-center obstruction. The upper estimate involving Hooley's function uses published inputs.

Two [Pell constructions](beyond-box-congruences/spacing.md) give the order of the smallest circular gap for real quadratic irrationals and bounds for gaps in the rectangular spectrum. The metric criterion implies lower-envelope prediction (13) of Aistleitner, El-Baz and Munsch under the three published inputs recorded in the guide. The upper-envelope problem is separate.

The [divisor-transfer proof](box-congruences-and-moments/lean/BeyondBox/DivisorTransfer/Main.lean) uses exact cancellation of complete periods, a balanced translation window and a recursive subdivision of a decreasing subgraph. The centered moment estimate remains open. The [conductor example](box-congruences-and-moments/lean/BeyondBox/Diagnostics/Loss.lean) explains why volume alone cannot control the reciprocal moment.

## 26 December 2026 · Almost sure limits near the inverse-square scale

[The uniform metric theorem](beyond-box-congruences/metric.md#almost-every-coefficient) reaches intervals of length $(\log N)^{2+\varepsilon}/N^2$ and all larger widths up to the stated fixed cutoff. In the ordered statistic it covers the entire range $0<t<2$ simultaneously. The proof cuts off repeated approximations and uses a harmonic estimate for equal products. The [exact dimension theorem](beyond-box-congruences/metric.md#exact-dimension-at-each-threshold) gives $2t/(2+t)$ for the failures and for each threshold level. The upper bounds are unconditional. The lower bounds use the mass transference principle of Beresnevich and Velani through an explicit rational-grid consequence. We obtain this same dimension for either choice of behavior at the threshold, simultaneously for the centered and ordered laws.

[The exact square-congruence mechanism](beyond-box-congruences/correlations.md#the-exact-congruence-mechanism) also has dimension $3/4$ with or without the arithmetic and pair requirements. Splitting the modulus over a difference and a sum gives a shorter proof using the Box divisor estimate.

## 26 December 2026 · Fourth-order failure for dilated squares

[The Lean counterexample](box-congruences-and-moments/lean/BeyondBox/Avoid/Counterexample.lean) addresses the [Rudnick–Sarnak–Zaharescu correlation conjecture, p. 38, equation (1.5)](https://www.math.tau.ac.il/~rudnick/papers/rsz.pdf#page=2). It supplies an irrational of every type above two whose convergent denominators have asymptotically full squarefree part on the logarithmic scale. A fixed smooth test has fourth correlation strictly above the Poisson integral along a subsequence. Every order from five on has unbounded upper limit for the corresponding test. The theorem takes no external mathematical estimate as a hypothesis.

[The set defined by the arithmetic conditions and the recurrence](beyond-box-congruences/correlations.md#size-of-the-set) has Hausdorff dimension exactly $3/4$. A [simultaneous theorem](beyond-box-congruences/correlations.md#ordinary-pairs-on-the-same-set) preserves this dimension while adding the ordinary pair law for every test and all circular pair exponents strictly between zero and $6/5$. The proof uses no outside estimates. A separate [variance argument](beyond-box-congruences/metric.md) bounds fluctuations of the pair count. It reuses the rational grid lemma and adds a finite Hardy inequality for repeated approximations.

The key move is to offset a prime-square fraction just beyond convergent accuracy while retaining its cluster of multiples. A [separated construction and two summable exclusions](beyond-box-congruences/correlations.md) preserve both arithmetic conditions. The separate questions of convergence in distribution of random-window counts and of consecutive spacings remain open here.

## 26 December 2026 · Shrinking windows and consecutive targets

The [shrinking-window theorem](beyond-box-congruences/thin.md) extends the product and quadratic pair laws to arcs shorter by any fixed power of the logarithm below one half. It gives a minimum-gap consequence and a uniform relative asymptotic for blocks of targets, including blocks longer than the modulus. The proof adds the ordinary Shiu bound as an explicit input. For small moduli, the [finite completion estimate](box-congruences-and-moments/lean/BeyondBox/Targets/Expansion.lean) is unconditional. The square-root logarithm endpoint remains open here.

## 26 December 2026 · An arithmetic criterion beyond the exponent test

The [continued-fraction criterion](beyond-box-congruences/endpoint.md) identifies exactly which irrational rotations give the quadratic pair law, assuming the two estimates below and the [published unit rectangle bound](https://arxiv.org/abs/1103.2879). The criterion also gives the moving-arc law uniformly in the center. [Necessity and divergence](box-congruences-and-moments/lean/BeyondBox/Endpoint/Obstruction.lean) use no analytic input.

The [two boundary examples](beyond-box-congruences/endpoint.md#two-examples-with-the-same-irrationality-exponent) have exponent three and satisfy the same growth condition on every integer denominator. The first has the pair law under the three inputs. The second has unbounded centered statistics at every positive radius without the analytic inputs.

The [finite averaging proof](box-congruences-and-moments/lean/BeyondBox/Drift/Model.lean) replaces integration over a moving band with a telescoping count of multiples. The proof uses a [reduction to a unit right side](box-congruences-and-moments/lean/BeyondBox/Hyperbola/Transform.lean) and isolates a single possible exceptional label.

## 26 December 2026 · Quadratic pair correlation and restricted divisors

The project now derives two proposed problem resolutions from [two explicit published estimates](beyond-box-congruences/rectangles.md#inputs-to-this-theorem). The [pair-correlation theorem](beyond-box-congruences/quadratic.md) covers every irrational of exponent below three and all fixed positive arc lengths on the mean-spacing scale, uniformly in the center. The [centered case](box-congruences-and-moments/lean/BeyondBox/Limit/Conjecture.lean) includes [Heath-Brown's Conjecture 1](https://arxiv.org/abs/0904.0714). The [restricted divisor sum](box-congruences-and-moments/lean/BeyondBox/Limit/Truelsen.lean) covers [Truelsen's Conjecture 2.2](https://arxiv.org/abs/0908.4389) without the additional rational type hypothesis.

The Lean proof includes an explicit approximation to the triangle of differences, its parity correction and the count at both arc endpoints. The statement for arbitrary bounded domains uses Jordan content by rectangular approximation. Verification of the specializations of the literature inputs and the match to the published conjectures remains a separate mathematical review.

## 26 December 2026 · Rational products in changing rectangles

The [rectangle theorem](beyond-box-congruences/rectangles.md) gives the main term uniformly in the position of a microscopic half-open arc and in reduced fractions throughout a power window. A row estimate applies even to an arbitrary sparse set of first coordinates. We combined it with a sieve, a bound for products with repeated primes and the divisor smoothing result below. A finite family of smooth cutoffs suffices to control all the divisor intervals. Two analytic estimates from the literature enter explicitly. This is the rectangle step in the proposed resolution of the pair-correlation problem.

## 26 December 2026 · Uniform smoothing of divisor sums

A [finite frequency proof](beyond-box-congruences/smoothing.md) replaces the continuous moment calculation in the revised quadratic pair-correlation draft. Grouping the eighth power by its total frequency makes the sixteenth moment uniform in shifts chosen after sampling. The [squarefree divisor estimate](box-congruences-and-moments/lean/BeyondBox/Pairs/B03.lean) follows from a classical reciprocal-prime estimate and Mathlib's Fourier inversion theorem. The proof also permits arbitrarily many primes in a bin above the required lower threshold. This result handles the smoothing step in the pair-correlation argument.

## 26 December 2026 · From boxes to measured blocks

[The follow-up development](beyond-box-congruences) studies overlapping linear measurements. Its [structured-set theorem](box-congruences-and-moments/lean/BeyondBox/BaseCase/Structured.lean) controls the rigid solutions simultaneously over the admissible weights. The deduction uses geometric model and arithmetic hypotheses as well as the truncated height inequality. The extension of the count to general measured blocks remains conditional on these data.

Two useful steps now have direct finite proofs. The [partition argument](box-congruences-and-moments/lean/BeyondBox/Cut/Image.lean) tracks subgroup densities under grid cuts. The [prime selection argument](box-congruences-and-moments/lean/BeyondBox/Specialization/Prime.lean) counts valuations after repeated division by linear factors. These proofs were developed while translating the original manuscript into Lean.

### Polynomial motion in the plane

A vanishing two-column determinant alone does not produce a bounded polynomial path on the original equation. The [contact-to-curve theorem](box-congruences-and-moments/lean/BeyondBox/Size/Source.lean) constructs a path on the relations of the motion. One part of the proof replaces a weighted resultant argument with a [one-variable interpolation](box-congruences-and-moments/lean/BeyondBox/Eliminant/Line.lean). The ordinary projective resultant remains an explicit input.

A [finite osculation test](box-congruences-and-moments/lean/BeyondBox/Osculation/Conclusion.lean) bounds exceptional starts. A [formal series argument](box-congruences-and-moments/lean/BeyondBox/Series) controls coefficients after normalization. Connecting all the required geometric and valuation data for the proposed stronger plane estimate is still open in this development.

## 26 December 2026 · Dedicated repository

Moved the two earlier Lean projects here from [their source revision](https://github.com/pissedmf/optimizationproblems/commit/ee56274d6b75b64cc3e593c0f68ef1b9d09df380). The [first standalone edition](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/tree/8d74e736cb2b3764761c50c297af579a08061c58) joins the integrated paper to a guide and a declaration graph.

## 23 December 2026 · Box congruences and reciprocal moments

The [integrated paper](box-congruences-and-moments/paper/BoxCongruences.pdf) organizes the translated unit-product count and the obstruction from subsets of reciprocal lists. The [companion argument](modular-hyperbolas-lean/Companion.lean) bypasses an unresolved geometric alternative in the initial translated-box proof. The [geometric inputs](box-congruences-and-moments/INPUTS.md) and the general mixed-conductor question remain visible in the statements.

Four results were separately checked against [independent target statements](box-congruences-and-moments/lean/Challenge.lean). They cover the finite polynomial path test, a uniform leading-ratio estimate, a lower bound for every subset of lists, and a long-period obstruction for three fifth powers. See the [proofs](box-congruences-and-moments/lean/Solution.lean) and [verification record](box-congruences-and-moments/lean/VERIFICATION.txt). The comparison with additional kernels applies to these four targets and their dependencies.
