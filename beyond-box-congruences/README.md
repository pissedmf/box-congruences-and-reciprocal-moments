# Beyond Box Congruences

This is a working formalization of the follow-up to [Box Congruences and Reciprocal Moments](../box-congruences-and-moments). It shares that project's Lean toolchain and imports the earlier results directly. The current installments cover measured blocks, polynomial paths, divisor smoothing, a rational product asymptotic, a continued-fraction criterion for quadratic pair correlation, shrinking windows, higher correlations, the exact spectrum of power scales, moving centers and extreme spacings. A complete proof of the collection is still in progress.

**Aditya Bhattad** directed this project and supplied the research manuscripts. He credits **6.3 Astra** with the primary mathematical research. **OpenAI Codex (GPT-6)** wrote the Lean development and verification scripts, revised the exposition and developed alternative proofs during formalization. See the [project history](../history.md).

## Moving centers, extreme gaps and divisor sums

* [Fixed coefficient and variable center](targets.md) gives a simultaneous almost-everywhere rate, dimension estimates, uniform convergence below both thresholds, and a converse at every center. The separate upper estimate for all arcs uses two published theorems.
* [Smallest gaps](spacing.md) separates the circular sequence from the ordered spectrum. It locates the Pell constructions and the metric lower-envelope criterion.
* [Divisor transfer](../box-congruences-and-moments/lean/BeyondBox/DivisorTransfer/Main.lean) proves the implication from an open centered translation moment to the error bound $O_\varepsilon(N^\varepsilon q^{1/(2r+2)}\sqrt{N/q})$ on every reduced class. The proof uses the [unit-adjusted centering](../box-congruences-and-moments/lean/BeyondBox/DivisorTransfer/Center.lean), [four moving strips](../box-congruences-and-moments/lean/BeyondBox/DivisorTransfer/Strips.lean) and [decreasing subgraphs](../box-congruences-and-moments/lean/BeyondBox/DivisorTransfer/Descent.lean). It imports the earlier two-factor box estimate through [HyperCompletion](../box-congruences-and-moments/lean/BeyondBox/HyperCompletion/Bridge.lean).
* [The conductor example](../box-congruences-and-moments/lean/BeyondBox/Diagnostics/Loss.lean) forces a loss of at least $p^{2h}/4$ at volume equal to the modulus. Its proof applies the [original necessity theorem](../box-congruences-and-moments/lean/BoxMoments/Arithmetic/Necessity.lean) to the full unit supports.

## Measured blocks and polynomial paths

Start at [BeyondBox.lean](../box-congruences-and-moments/lean/BeyondBox.lean). Names below are relative to the `BeyondBox` namespace. Each link goes to an actual Lean source file. The hypotheses in the theorem statements are part of the claims.

| Question | Entry point | What is proved |
| --- | --- | --- |
| How do short lattice directions constrain a progression? | [Geometry](../box-congruences-and-moments/lean/BeyondBox/Geometry) | Flat estimates in both directions using lattice averages, packing and integer spans. |
| How can a grid be cut without losing the flat factor? | [Cut.prime_cover](../box-congruences-and-moments/lean/BeyondBox/Cut/Image.lean) | An aligned cover from finite subgroup and volume counts. |
| Can a convenient smaller prime be chosen? | [Specialization.good_prime](../box-congruences-and-moments/lean/BeyondBox/Specialization/Prime.lean) | A quantitative prime choice with an exceptional set, by polynomial division and counting prime powers. Further [transfer](../box-congruences-and-moments/lean/BeyondBox/Specialization/Conclusion.lean) needs the arithmetic data for the parameter chart. |
| Where does geometry enter the measured-block bound? | [BaseCase.structured](../box-congruences-and-moments/lean/BeyondBox/BaseCase/Structured.lean) | From truncated heights, realization of the models, arithmetic on the chart and progression covers to a single choice of constants valid for all of the admissible weights. |
| What follows for products and reciprocal sums? | [Products](../box-congruences-and-moments/lean/BeyondBox/Products.lean), [Scalar](../box-congruences-and-moments/lean/BeyondBox/Scalar.lean), [Bilinear](../box-congruences-and-moments/lean/BeyondBox/Bilinear.lean) | Lower bounds by counting, upper bounds and energy estimates from multilinear comparisons, and a bilinear saving from moments. |
| When are low-degree paths exceptional? | [Jacobian](../box-congruences-and-moments/lean/BeyondBox/Jacobian), [Smooth.grid](../box-congruences-and-moments/lean/BeyondBox/Smooth/Grid.lean) | Characteristic-zero differentiation and polynomial degree comparisons give uniform large-characteristic exceptional loci and grid bounds under the indicated rank conditions. |
| How is a polynomial relation among variations found? | [Size.Source.curve](../box-congruences-and-moments/lean/BeyondBox/Size/Source.lean) | Cleared contacts, independent variations and the ordinary projective resultant input give a controlled relation and a nonconstant polynomial path on it. |
| How can an inexact osculation be ruled out? | [Osculation.path_free](../box-congruences-and-moments/lean/BeyondBox/Osculation/Conclusion.lean), [Osculation.impossible](../box-congruences-and-moments/lean/BeyondBox/Osculation/Parameter.lean) | The first gives a uniform exceptional-point bound with a singular-locus allowance. The second derives a contradiction from specified normalization, valuation and test data. |

### Assumptions to inspect first

* [BaseCase.Layout.Models](../box-congruences-and-moments/lean/BeyondBox/BaseCase/Realization.lean) quantifies over supports, and requires both geometric data and the lifting of suitable arithmetic tuples to the prescribed open sets. This is a substantive geometric requirement beyond the height hypothesis. The proof uses [height limits](../box-congruences-and-moments/lean/BeyondBox/Height), [joint determinants](../box-congruences-and-moments/lean/BeyondBox/Joint), [polarizations](../box-congruences-and-moments/lean/BeyondBox/Polarization) and [contact inequalities](../box-congruences-and-moments/lean/BeyondBox/Contact).
* The [chart](../box-congruences-and-moments/lean/BeyondBox/Specialization) still requires arithmetic elimination and height information. The [scalar and mixed endpoints](../box-congruences-and-moments/lean/BeyondBox/BaseCase/Endpoint.lean) expose the corresponding assumptions. The upstream [Vojta input](../box-congruences-and-moments/INPUTS.md) remains external.
* The stronger plane estimate is **proposed**. The [ordinary resultant facts](../box-congruences-and-moments/lean/BeyondBox/Eliminant/Ordinary.lean) are an explicit premise. The [nonlinear transformation law](../box-congruences-and-moments/lean/BeyondBox/Eliminant/Weight.lean) is proved here. Producing the large independent family from the geometry of the special fibre, passing to a normalization with a regular inverse, and constructing the needed valuations from the same sequence remain distinct obligations. The relation for the infinitesimal motion and the original equation are different objects.

## Quadratic pair correlation

Start at the [pair-correlation guide](quadratic.md). It links to the exact statements for Heath-Brown's Conjecture 1, Truelsen's Conjecture 2.2 and the wider range of irrationality exponents below three. The conclusions are derived from **two published analytic estimates** taken as explicit hypotheses. The [rectangle guide](rectangles.md) explains their specializations and the proof of the rational product asymptotic. The [divisor smoothing guide](smoothing.md) follows the finite frequency argument.

The [endpoint guide](endpoint.md) gives an exact criterion at arbitrary irrational rotations. Necessity and the divergence theorem use no analytic estimates. Sufficiency adds the published unit rectangle estimate to the two preceding inputs. The proof includes the reduction to unit right sides and a discrete average over moving bands.

The [shrinking-window guide](thin.md) follows the proof for arcs of length $c/(NH)$, its minimum-gap consequence and the asymptotic for consecutive congruence targets. It lists the additional ordinary mean-value estimate used here.

## Higher correlations

The [higher-correlation guide](correlations.md) compares the formal counterexample with equation (1.5) of Rudnick, Sarnak and Zaharescu. It also explains why the same proof leaves the separate distributional question open. The offset construction has exact Hausdorff dimension $3/4$ for squares. The [variance guide](metric.md) derives the almost sure limit down to logarithmic multiples of the inverse-square scale. The [exact dimension theorem](metric.md#exact-dimension-at-each-threshold) uses one explicit mass transference input for its lower bounds. [The simultaneous theorem](correlations.md#ordinary-pairs-on-the-same-set) adds the ordinary pair law for every admissible test to the counterexamples.

## Reproduce

From the repository root, with [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later installed, run

```sh
cd box-congruences-and-moments/lean
lake exe cache get
python3 scripts/verify_beyond.py
```

The script builds `BeyondBox`, imports all declaration bodies, checks the dependencies of every constant against `propext`, `Classical.choice` and `Quot.sound`, and replays every module with `leanchecker`. A missing module or a warning fails the check. An assumption passed as a theorem argument is independent of this axiom audit. Read the expanded hypotheses before using a conditional bound.
