# Project history

[Landmark results](landmarks.md) pairs each named problem with the answer proposed here, its hypotheses and the corresponding proof. [Box](box-congruences-and-moments/guide#numbered-results) and [Beyond](beyond-box-congruences/RESULTS.md) have separate indexes of the full results.

Dates record work in this repository and its predecessor. They indicate when results were checked or added to the project. Priority in the literature and independent mathematical review are separate questions.

Aditya Bhattad supplied the manuscripts and directed the project. He credits **6.3 Astra** with the primary research. **OpenAI Codex (GPT-6)** integrated and revised the exposition, wrote the Lean proofs and checks, and developed several alternative arguments during formalization.

## 29–30 December 2026 · Scope of the claims

The expanded [Box abstract](https://hexagonmath.org/2612.09620v2) identifies the three consequences for Cilleruelo and Garaev and the sharp cases of the reciprocal moment estimate. The Box manuscript is unchanged.

The revised Beyond paper identifies the range $d\ge3$ in the [one-band estimate](landmarks.md#spherical-lattice-points). The [new-points comparison](landmarks.md#new-points) credits Barcau and Țurcaș for unconditional quadratic density zero, and discusses results of Khawaja and Siksek and of Mocanu and Țurcaș. The proposed contribution in this section is a conditional power saving for each fixed degree over the rationals. The theorem statements and Lean proofs are unchanged.

## 27–28 December 2026 · Hexagon preprints

Hexagon published [Box congruences and reciprocal moments](https://hexagonmath.org/2612.09620v1) on 27 December and [Beyond Box Congruences](https://hexagonmath.org/2612.09630v1) on 28 December. The [accompanying repository revision](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/tree/d8fb81ec18ee6b6fea70bce3a40fe19e8376468c) contains the Lean sources, proof graphs and verification records. The Hexagon source archive for Beyond groups sections by chapter and adds Unicode mappings for mathematical symbols.

The revised abstract of Beyond makes the assumption in Section 5.5 explicit. The positive multipliers are independent and identically distributed, as in the [Lean definition of the random environment](box-congruences-and-moments/lean/BeyondBox/ProductDensity/Products.lean#L56-L57). The paper and proofs were unchanged.

The original release of Beyond has identifier [hexagon:2612.09630v1](https://hexagonmath.org/2612.09630v1) in the public catalog and [BibTeX](https://hexagonmath.org/api/bibtex/2612.09630v1). At publication the PDF carried a v2 stamp whose margin link returned 404.

## 27 December 2026 · Small points on twists

For the split curve $d y^2=x^3-x$, a [direct count](beyond-box-congruences/guide#step-log) gives a lower bound of order $\sqrt X(\log X)^4$ for each fixed positive $\alpha$ under the stated quartic-surface estimate. The four logarithms come from four independent harmonic sums. At $\alpha=1/240$ this disagrees with the cubic power of the logarithm in the positive-height count in [Petit’s preprint, version 3, page 3](https://arxiv.org/pdf/2004.02500v3#page=3). This comparison concerns that formulation. It uses [Salberger’s Theorem 0.5](https://doi.org/10.1112/plms.12508).

The [short-range count](beyond-box-congruences/guide#step-short-point) handles $0<\alpha\le 1/88$ with the surface and number-field inputs. For the [extension through $1/8$](beyond-box-congruences/guide#step-long-point), the proof separates directions from twists and charges losses to independent pairs. It uses (V) and geometric models. The [increment argument](beyond-box-congruences/guide#step-gain) then compares any two fixed thresholds from $1/8$ to $0.1252$. Under its additional analytic hypotheses the leading coefficient, if it exists at both thresholds, must increase. The full asymptotic above $1/8$ remains open here.

For several independent points and a fixed cap $c\log X$, the [rank formula](beyond-box-congruences/guide#step-rank) uses the maximum over independent odd maps. The [parameter count](beyond-box-congruences/guide#step-parameters) now derives the exact square-part masses, angular bounds and lattice sums for both kinds of height restriction. The geometric atlas, its identification with the intended covers and the [other input data](beyond-box-congruences/INPUTS.md#fields-and-twists) remain explicit.

## 27 December 2026 · Counting distinct fields

Two symmetry arguments control repeated parameters. The [specialization argument](beyond-box-congruences/guide#step-fields) first discards exceptional coincidences and then divides by the base transformations. The [new-point argument](beyond-box-congruences/guide#step-new) fixes a moving support before applying the height inequality. Both require geometric comparisons. The [degree-six example](beyond-box-congruences/guide#step-s3) separates the symbolic estimate from [two numerical enclosures](beyond-box-congruences/checks).

The [prescribed-square construction](beyond-box-congruences/guide#step-power) uses estimates for translates of a cubic and a sieve for repetitions. With the specified curve, prime, local and height inputs, it gives lower-bound exponents $11/564$ for the regular $A_5$ field count, $55/188$ for distinct totally real quintic discriminants with that closure group and $55/94$ for quadratic bases of each sign admitting an everywhere unramified $A_5$ extension. Each exponent allows an arbitrarily small loss. The [compositum argument](beyond-box-congruences/guide#step-many-fields) now uses the proved parameter supply directly.

A separate [quintic example](beyond-box-congruences/guide#step-quintic) computes the integral basis and power-basis index 847 without those external counting estimates. It illustrates the distinction between a polynomial discriminant and the field discriminant.

## 27 December 2026 · Random products and local laws

For a finite set of $M$ distinct digits with positive independent, identically distributed multipliers $Y$ of absolutely continuous law, assume $\mathbb E|\log Y|<\infty$ and put $\chi=-\mathbb E\log Y>0$. The [full digit image](beyond-box-congruences/guide#step-density) almost surely contains an interval exactly when $\log M>\chi$. At equality and below, it has Lebesgue measure zero. This addresses [Question 1 of Peres, Simon and Solomyak](https://arxiv.org/pdf/math/0502200#page=20). The proof for a general digit law uses a uniform bound on prefix probabilities. The stronger density conclusion for sums holds simultaneously for every nonzero direction under its two rate conditions. These Lean results use no additional research estimate.

For ordinary integers, a [coupling and two prime estimates](beyond-box-congruences/guide#step-profile) enter the transfer to a local divisor law. The [critical obstruction](beyond-box-congruences/guide#step-critical) uses Erdős–Kac to show how a large atom prevents uniform approximation. In the [localized Titchmarsh argument](beyond-box-congruences/guide#step-local), the choice of search and sieve parameters is proved from four analytic estimates. The hypotheses are recorded in the [input guide](beyond-box-congruences/INPUTS.md#analytic-inputs-and-open-estimates).

## 27 December 2026 · A plane bound and modular mean values

The [plane estimate](beyond-box-congruences/guide#step-plane) now connects infinitesimal motion to high contact on the special fibre. A rank contradiction on its normalized components excludes a strict-box failure. The proof still needs compatible geometric data for the same family, as well as the height, resultant and covering inputs. The [arithmetic chart argument](beyond-box-congruences/guide#step-chart) constructs the prime, the replacement and the passage back to the original constraints.

For [modular power sums](beyond-box-congruences/guide#step-mom), separate contact orders charge a factor $\max(1,N^k/p)$ for each degree $k$. Descending through subsets controls the exceptional weighted tuples. At $N$ comparable with $\sqrt p$, only the cubic contributes to the loss for degrees one, two and three. The [geometric comparison](beyond-box-congruences/guide#step-chartmom) and the independent [sixth-moment question](beyond-box-congruences/guide#step-sixth-open) are distinguished in the Lean statements.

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

A [finite osculation test](box-congruences-and-moments/lean/BeyondBox/Osculation/Conclusion.lean) bounds exceptional starts. A [formal series argument](box-congruences-and-moments/lean/BeyondBox/Series) controls coefficients after normalization. At this stage the local comparison and the global estimate were separate. The [later argument](beyond-box-congruences/guide#step-plane) connects them under the indicated geometric inputs.

## 26 December 2026 · Dedicated repository

Moved the two earlier Lean projects here from [their source revision](https://github.com/pissedmf/optimizationproblems/commit/ee56274d6b75b64cc3e593c0f68ef1b9d09df380). The [first standalone edition](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/tree/8d74e736cb2b3764761c50c297af579a08061c58) joins the integrated paper to a guide and a declaration graph.

## 23 December 2026 · Box congruences and reciprocal moments

The [integrated paper](box-congruences-and-moments/paper/BoxCongruences.pdf) organizes the translated unit-product count and the obstruction from subsets of reciprocal lists. The [companion argument](modular-hyperbolas-lean/Companion.lean) bypasses an unresolved geometric alternative in the initial translated-box proof. The [geometric inputs](box-congruences-and-moments/INPUTS.md) and the general mixed-conductor question remain visible in the statements.

Four results were separately checked against [independent target statements](box-congruences-and-moments/lean/Challenge.lean). They cover the finite polynomial path test, a uniform leading-ratio estimate, a lower bound for every subset of lists, and a long-period obstruction for three fifth powers. See the [proofs](box-congruences-and-moments/lean/Solution.lean) and [verification record](box-congruences-and-moments/lean/VERIFICATION.txt). The comparison with additional kernels applies to these four targets and their dependencies.
