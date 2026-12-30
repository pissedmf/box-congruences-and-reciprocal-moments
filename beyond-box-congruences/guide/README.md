# Beyond Box Congruences · proof guide

170 proof steps · 395 statements · 24,730 named declarations · 133,997 references

[Download the interactive graph](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/raw/refs/heads/main/beyond-box-congruences/guide/ProofGraph.html) · [Read the paper](../paper/BeyondBoxCongruences.pdf) · [Inputs](../INPUTS.md) · [Project history](../../history.md)

Save the HTML file and open it in a recent browser. The two views share a search box. **Paper results** shows the argument and any outstanding steps. **Lean declarations** follows references in statements and proof terms. Open **Lean type and axioms** to inspect the hypotheses on a linked declaration. **Trace to inputs** lists shortest paths to named premises.

The types below each result in the graph are printed by Lean. They may use notation and omit implicit arguments. A theorem argument is a hypothesis, even when the proof uses only the standard axioms.

The sketches track the main results. The declaration view reads each compiled module, including private proof bodies, and follows generated helpers to their next named source declarations. It retains just the part of Box reached from Beyond. External library internals and unnamed helpers are omitted. A reference in a statement can record a hypothesis. Inspect the full theorem before applying it.

## Find a proof

1. [The box theorem](#chapter-1)
2. [Overlapping measurements](#chapter-2)
3. [Sparse equations and plane curves](#chapter-3)
4. [Quadratic differences and gaps](#chapter-4)
5. [Moments and local laws](#chapter-5)
6. [Radicals and distinct fields](#chapter-6)
7. [Quadratic twists](#chapter-7)
8. [Further questions](#chapter-8)

## Where an argument stops

* **[Presentations for the box estimate](#step-boxdata)** — The earlier comparison needs fixed models, local height formulas and arithmetic restrictions. These must be supplied to instantiate the count.
* **[Centered translation moment](#step-open-translate)** — The transfer to an individual reduced class requires this moment bound with unit-adjusted centering. The paper establishes the transfer and leaves this stronger premise open.
* **[Geometric data for each support](#step-models)** — Supply compatible compactifications, resolutions, height frames, restrictions and reductions on the prepared support charts. The next step constructs the lift for a given arithmetic tuple.
* **[Curve and projection data](#step-sparse-charts)** — Supply the geometry of the normalized curve, bounded degrees, generic projections and the normalizations of general plane sections. The count on a grid is proved separately.
* **[Ordinary resultant data](#step-resultant)** — The elimination step takes ordinary projective resultant facts as input. The file separates those data from the transformations and degree estimates proved in this project.
* **[Family and deformation data](#step-plane-data)** — The normalization, specialization of components, compactification, resolution and compatible local charts must realize the same family. Lean requires these data explicitly.
* **[Mixed multiplicative energy](#step-mixedenergy)** — The proposed energy estimate for one structured input and an arbitrary comparison set remains open. A single large fibre cannot decide it.
* **[Critical-line control for the Gaussian case](#step-hecke)** — The special example takes Hecke GRH, a critical-line bound and the shifted Mellin formula. GRH itself is conjectural.
* **[Character prefixes](#step-char)** — Lean accepts the square-root prefix bound for each divisor modulus. Its deduction from Dirichlet GRH is external.
* **[Upper envelope](#step-miss)** — The second moment does not quantify the probability of missing every admissible fraction on a whole block of scales. Prediction (14) remains open here.
* **[Resolution and graph data](#step-chartmom)** — Supply a log resolution frame for a homogeneous log canonical hypersurface of degree equal to the ambient dimension. Counting also requires the progression cover, the small-range models, affine graph models and compatible heights.
* **[Sixth moment for odd moduli](#step-sixth-open)** — The centered sixth-moment hypothesis for odd moduli remains open. The fixed-scale pair theorem in Chapter 4 takes a different route.
* **[Uniform twisted prefix estimate](#step-twisted-input)** — Supply the square-root estimate with a subpower loss for each nonprincipal Dirichlet character and the stated range of real twists. The paper explains the implication from Dirichlet GRH outside Lean. GRH remains conjectural.
* **[Every coefficient at scale 11/10](#step-universal)** — Almost every center, most multipliers and a family of chosen coefficients each allow exceptions. The missing cancellation concerns the actual convergents of a given coefficient.
* **[Curve bound and resolutions](#step-curve)** — Supply a uniform point estimate for curves, fixed resolutions, discrepancies and height data. Even the empty-boundary cases have these additional requirements.
* **[The homogeneous two-prime question](#step-twoprime)** — The statements about typical coefficients, finite type and individual primes leave the proposed homogeneous law for every coefficient with primes 2 and 3 open.
* **[Fixed pairs and local metrics](#step-radmodel)** — Supply the global pairs, divisors and compatible local height comparisons for the radical inequality. Their construction is external.
* **[Quotient and support families](#step-pointsmodel)** — Supply quotient charts, local different formulas, orbit identifications, fixed heights and moving families. They are not derived from an arbitrary curve in Lean.
* **[Arithmetic and geometric data for covers](#step-cover-model)** — Specify the branch and chart data for a fixed cover. Identify the connected fibre labels with distinct field classes of the indicated discriminants. The comparison of coincident fibres needs the symmetry graphs of this same cover.
* **[Twists of the quintic family](#step-diagonal-model)** — Realize the resolutions for the screened parameters and the twists of the family. Specify the splitting data for irreducible specializations. The estimate for the number of successful parameters is then a conclusion.
* **[Ramification for the lifted quotient](#step-lifting-model)** — Use a continuous quotient over the prescribed map with compatible ramification at the good and bad places. The twisted parameter boxes have to be supplied for every orbit.
* **[Curve and projection results](#step-cubic-bg)** — The general inputs cover finite étale orbits, completion of curves, Riemann–Hurwitz, Hasse–Weil, the differential criterion for dominance, projections of bounded degree and plane Bézout. The arithmetic families are then constructed in Lean.
* **[Parameter charts for independent points](#step-rank-model)** — Supply a compatible geometric atlas, height transport, specialization and comparisons on pairs. The primitive binary chart must carry homogeneous point coordinates or the local duplication and polar integration data for binding maps.
* **[Local roots and Euler products](#step-dedekind)** — For each irreducible factor, provide the degree-one prime identification at good primes and the Dedekind zeta Euler product. The positive residue follows in Mathlib.
* **[Geometry and groups for pairs](#step-point-geom)** — Supply the binary presentations, Kummer geometry and free coordinates with the quadratic multiplication law for each positive squarefree twist. There is no hypothesis on the number of independent pairs.
* **[Beyond the determinant transition](#step-edge)** — The increment between two cutoffs gives a lower bound. Existence and evaluation of the leading equivalent at a fixed cutoff above 1/8 remain open here.
* **[A larger prescribed square](#step-square-test)** — A proof at κ = 8/5 would need to pass the analytic cutoff 25/16 while retaining the exact square part. Repetition control has its own threshold at two.

<a id="chapter-1"></a>

## 1. The box theorem

[Jump to the chapter list](#find-a-proof)

<a id="step-height"></a>

### Ch. 1 · Input · Truncated height inequality

**Research input** · Fix a geometric pair before choosing the exceptional locus. The earlier Box project passes the required height inequality as an explicit argument. The proof in the external development is outside this dependency audit.

[Paper source](../paper/BeyondBoxCongruences.tex#L179) · [`BoxMoments.Geometry.Truncated`](../../box-congruences-and-moments/lean/BoxMoments/Geometry/Height.lean#L30) · [Research reference](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md)

<a id="step-boxdata"></a>

### Ch. 1 · Input · Presentations for the box estimate

**Data to supply** · The earlier comparison needs fixed models, local height formulas and arithmetic restrictions. These must be supplied to instantiate the count.

Uses [Truncated height inequality](#step-height)

[Paper source](../paper/BeyondBoxCongruences.tex#L199) · [`BoxMoments.Vojta.Presentation`](../../box-congruences-and-moments/lean/BoxMoments/Vojta/Specialization.lean#L30) · [`BoxMoments.Leading.StrictRanges`](../../box-congruences-and-moments/lean/BoxMoments/Counting/Endpoint.lean#L104)

<a id="step-box"></a>

### Ch. 1 · Main · The earlier box comparison

**Conditional proof** · Apply the original theorem to a prescribed number of linear factors. Fourier completion uses short prefixes of the two-factor case.

Uses [Presentations for the box estimate](#step-boxdata)

[Paper source](../paper/BeyondBoxCongruences.tex#L199) · [`BoxMoments.modular_hyperbola`](../../box-congruences-and-moments/lean/BoxMoments/Counting/Products.lean#L129)

<a id="step-open-translate"></a>

### Ch. 1 · Question · Centered translation moment

**Open scope** · The transfer to an individual reduced class requires this moment bound with unit-adjusted centering. The paper establishes the transfer and leaves this stronger premise open.

[Paper source](../paper/BeyondBoxCongruences.tex#L320) · [`DivisorTransfer.MomentInput`](../../box-congruences-and-moments/lean/BeyondBox/DivisorTransfer/Discrepancy.lean#L46)

<a id="step-translate"></a>

### Ch. 1 · Transfer · Reduced divisor classes

**Conditional proof** · Four moving strips and a descent in height convert the proposed centered translation moment into an error bound for individual reduced classes. The moment estimate is open.

Uses [The earlier box comparison](#step-box) · [Centered translation moment](#step-open-translate)

[Paper source](../paper/sections/divisortransfer.tex#L1) · [`DivisorTransfer.transfer_of_strict`](../../box-congruences-and-moments/lean/BeyondBox/DivisorTransfer/Main.lean#L52)

<a id="step-visible"></a>

### Ch. 1 · Projection · Visible points

**Conditional proof** · Apply Möbius inversion to the coordinates. Complete small divisors and sum the larger ones with harmonic weights in overlapping intervals.

Uses [Unit modular rectangles](#step-units) · [The earlier box comparison](#step-box)

[Paper source](../paper/sections/projected-boxes.tex#L15) · [`ProjectedBoxes.visible_asymptotic`](../../box-congruences-and-moments/lean/BeyondBox/ProjectedBoxes/Visible.lean#L75) · [`ProjectedBoxes.box_input`](../../box-congruences-and-moments/lean/BeyondBox/ProjectedBoxes/Main.lean#L26)

<a id="step-nonprimitive"></a>

### Ch. 1 · Obstruction · Why representatives matter

**Lean proof** · Give every offset pair a distinct auxiliary prime, then choose translations by simultaneous congruences. Each product is unchanged modulo the original modulus, but every pair acquires a common prime divisor.

[Paper source](../paper/sections/projected-boxes.tex#L74) · [`ProjectedBoxes.shift_obstruction`](../../box-congruences-and-moments/lean/BeyondBox/ProjectedBoxes/Shift.lean#L55)


<a id="chapter-2"></a>

## 2. Overlapping measurements

[Jump to the chapter list](#find-a-proof)

<a id="step-proper"></a>

### Ch. 2 · Example · Paths invisible to a linear map

**Lean proof** · A line can move the digits without changing the measurement. Cut the digit box at the indicated widths and use properness to bound the integral directions.

[Paper source](../paper/sections/projected-boxes.tex#L83) · [`ProjectedBoxes.insensitive_path`](../../box-congruences-and-moments/lean/BeyondBox/ProjectedBoxes/Projection.lean#L27) · [`ProjectedBoxes.reduce_to_curve`](../../box-congruences-and-moments/lean/BeyondBox/ProjectedBoxes/Curve.lean#L91) · [`ProjectedBoxes.benchmark_cover`](../../box-congruences-and-moments/lean/BeyondBox/ProjectedBoxes/Widths.lean#L96) · [`ProjectedBoxes.direction_bound`](../../box-congruences-and-moments/lean/BeyondBox/ProjectedBoxes/Degrees.lean#L71) · [`ProjectedBoxes.determinant`](../../box-congruences-and-moments/lean/BeyondBox/ProjectedBoxes/Degrees.lean#L52)

<a id="step-geometry"></a>

### Ch. 2 · Lattice · Flat factors on integer grids

**Lean proof** · Use short lattice vectors to isolate a flat. Counting the image of an aligned grid in a finite quotient gives a cover at the smaller prime while retaining the dependence on the flat.

[Paper source](../paper/BeyondBoxCongruences.tex#L458) · [`Covers.flat`](../../box-congruences-and-moments/lean/BeyondBox/Cut/Transfer.lean#L56) · [`Cut.prime_cover`](../../box-congruences-and-moments/lean/BeyondBox/Cut/Image.lean#L105)

<a id="step-primes"></a>

### Ch. 2 · Transfer · Choose a smaller prime

**Lean proof** · Polynomial division controls the exceptional primes. Counting prime powers leaves a usable prime in the permitted range.

[Paper source](../paper/sections/goodprime.tex#L30) · [`Specialization.good_prime`](../../box-congruences-and-moments/lean/BeyondBox/Specialization/Prime.lean#L24)

<a id="step-contacts"></a>

### Ch. 2 · Local · Simultaneous contact orders

**Lean proof** · A joint minor records several local vanishing conditions at once. The determinant divisibility and contact bounds keep the costs of additional markings visible.

[Paper source](../paper/sections/contact.tex#L1) · [`Joint.divides`](../../box-congruences-and-moments/lean/BeyondBox/Joint/Residue.lean#L42) · [`Contact.simultaneous`](../../box-congruences-and-moments/lean/BeyondBox/Contact/Simultaneous.lean#L34) · [`Polarization.Models.simultaneous`](../../box-congruences-and-moments/lean/BeyondBox/Polarization/Uniform.lean#L40)

<a id="step-models"></a>

### Ch. 2 · Geometry · Geometric data for each support

**Data to supply** · Supply compatible compactifications, resolutions, height frames, restrictions and reductions on the prepared support charts. The next step constructs the lift for a given arithmetic tuple.

[Paper source](../paper/sections/support-models.tex#L18) · [`SupportModels.Geometries`](../../box-congruences-and-moments/lean/BeyondBox/SupportModels/Realize.lean#L94) · [`SupportModels.GeometryInput`](../../box-congruences-and-moments/lean/BeyondBox/SupportModels/Realize.lean#L77) · [`SupportModels.Cover`](../../box-congruences-and-moments/lean/BeyondBox/SupportModels/Cover.lean#L55) · [`BaseCase.Layout.Realizations`](../../box-congruences-and-moments/lean/BeyondBox/BaseCase/Conclusion.lean#L35)

<a id="step-realize"></a>

### Ch. 2 · Geometry · Lift a tuple to the support model

**Conditional proof** · Fit each tuple to the fixed geometric data, choose compatible finite lifts, and recover the geometric realization required in the comparison.

Uses [Geometric data for each support](#step-models) · [Simultaneous contact orders](#step-contacts)

[Paper source](../paper/sections/support-models.tex#L19) · [`SupportModels.realizations`](../../box-congruences-and-moments/lean/BeyondBox/SupportModels/Realize.lean#L99) · [`SupportModels.models`](../../box-congruences-and-moments/lean/BeyondBox/SupportModels/Realize.lean#L85)

<a id="step-chart"></a>

### Ch. 2 · Arithmetic · Arithmetic replacement in a chart

**Lean proof** · Use bounded polynomial division at a modular point. Select a bounded packet of tests, then lift the parameter to a number field with controlled degree and height.

Uses [Choose a smaller prime](#step-primes)

[Paper source](../paper/sections/arithmetic-chart.tex#L114) · [`ArithmeticChart.uniform`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Base.lean#L93) · [`ArithmeticChart.small_solution`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Lift.lean#L62) · [`ArithmeticChart.lift`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Lift.lean#L90) · [`ArithmeticChart.replacement`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Lift.lean#L103)

<a id="step-cosets"></a>

### Ch. 2 · Input · Proper coset progressions

**Research input** · Green and Ruzsa, Theorem 1.1, places each set of bounded doubling in a proper coset progression with controlled rank and size. Apply it with the group and doubling constant fixed.

[Paper source](../paper/sections/arithmetic-chart.tex#L140) · [`ArithmeticChart.GreenRuzsa`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Freiman.lean#L22) · [`PlaneEstimate.Additive`](../../box-congruences-and-moments/lean/BeyondBox/PlaneEstimate/Bridge.lean#L38) · [Research reference](https://arxiv.org/abs/math/0505198)

<a id="step-structured"></a>

### Ch. 2 · Main · Overlapping measurements

**Conditional proof** · Transfer a grid to the comparison with the chosen pair, then cover sets of bounded doubling by proper coset progressions. Choose constants before the local weights. The scalar and mixed estimates record their respective degree and volume budgets.

Uses [Flat factors on integer grids](#step-geometry) · [Truncated height inequality](#step-height) · [Lift a tuple to the support model](#step-realize) · [Arithmetic replacement in a chart](#step-chart) · [Proper coset progressions](#step-cosets)

[Paper source](../paper/sections/plane-estimate.tex#L102) · [`ArithmeticChart.grid`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Comparison.lean#L38) · [`ArithmeticChart.progressions`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Freiman.lean#L33) · [`ArithmeticChart.structured_of_cosets`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Freiman.lean#L47) · [`ArithmeticChart.scalar`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Comparison.lean#L49) · [`ArithmeticChart.mixed_estimate`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Comparison.lean#L44)

<a id="step-applications"></a>

### Ch. 2 · Consequences · Products and reciprocal moments

**Conditional proof** · Apply the measured bounds to product fibres. For reciprocal sums keep the overlap of subsets in the conductor comparisons. The multiset statement records multiplicities.

Uses [Overlapping measurements](#step-structured)

[Paper source](../paper/BeyondBoxCongruences.tex#L420) · [`ArithmeticChart.product_estimate`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Fibres.lean#L40) · [`ArithmeticChart.reciprocal_estimate`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Reciprocal.lean#L50) · [`ArithmeticChart.bilinear_estimate`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Bilinear.lean#L64) · [`Mixed.multiset`](../../box-congruences-and-moments/lean/BeyondBox/Mixed/Count.lean#L54)

<a id="step-prog"></a>

### Ch. 2 · Progressions · Energy and the quarter threshold

**Conditional proof** · Use a common energy container on large progressions. The Burgess amplification also needs the complete character moment of Treviño, Theorem A.

Uses [Overlapping measurements](#step-structured)

[Paper source](../paper/sections/progression-shift.tex#L75) · [`ArithmeticChart.energy`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Energy.lean#L26) · [`ProgressionShift.quarter_threshold`](../../box-congruences-and-moments/lean/BeyondBox/ProgressionShift/Main.lean#L22) · [Research reference](https://arxiv.org/pdf/1412.3062#page=2)

<a id="step-norm"></a>

### Ch. 2 · Applications · Circles and mixed norms

**Conditional proof** · Use the determinant of multiplication for the norm and an affine flat estimate for the measurement. The unequal-length examples test where rank and invertibility enter.

Uses [Overlapping measurements](#step-structured)

[Paper source](../paper/BeyondBoxCongruences.tex#L444) · [`ArithmeticChart.norm_set`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Levels.lean#L33) · [`ArithmeticChart.circles`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Circle.lean#L38) · [`ArithmeticChart.sparse_matrix`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Matrices.lean#L35) · [`ArithmeticChart.unequal_lengths`](../../box-congruences-and-moments/lean/BeyondBox/ArithmeticChart/Examples.lean#L69)


<a id="chapter-3"></a>

## 3. Sparse equations and plane curves

[Jump to the chapter list](#find-a-proof)

<a id="step-jacobian"></a>

### Ch. 3 · Paths · Exceptional loci on a grid

**Lean proof** · Differentiate the finite path equations in characteristic zero. A rank obstruction and bounds on the degree of the exceptional locus then control bad grid starts in large characteristic under the stated rank conditions.

[Paper source](../paper/sections/jacobian.tex#L1) · [`Jacobian.obstruction`](../../box-congruences-and-moments/lean/BeyondBox/Jacobian/Row.lean#L60) · [`Jacobian.smooth_adjoin`](../../box-congruences-and-moments/lean/BeyondBox/Jacobian/Smooth.lean#L72) · [`Smooth.grid`](../../box-congruences-and-moments/lean/BeyondBox/Smooth/Grid.lean#L26)

<a id="step-sparse-charts"></a>

### Ch. 3 · Geometry · Curve and projection data

**Data to supply** · Supply the geometry of the normalized curve, bounded degrees, generic projections and the normalizations of general plane sections. The count on a grid is proved separately.

[Paper source](../paper/sections/sparse-applications.tex#L1) · [`SparseApplications.Geometric.Curve`](../../box-congruences-and-moments/lean/BeyondBox/SparseApplications/Lift.lean#L25) · [`SparseApplications.CurveData`](../../box-congruences-and-moments/lean/BeyondBox/SparseApplications/Curve.lean#L60) · [`SparseApplications.Projection.Sections`](../../box-congruences-and-moments/lean/BeyondBox/SparseApplications/Projection.lean#L58)

<a id="step-sparse"></a>

### Ch. 3 · Curves · Cubic thresholds and weighted observations

**Conditional proof** · Use the generator of a moving polynomial path to separate the rational case. Bound weighted observations on a copied grid and pass to plane sections. A cylinder gives the lower construction.

Uses [Overlapping measurements](#step-structured) · [Exceptional loci on a grid](#step-jacobian) · [Curve and projection data](#step-sparse-charts)

[Paper source](../paper/sections/sparse-applications.tex#L99) · [`SparseApplications.Geometric.classification`](../../box-congruences-and-moments/lean/BeyondBox/SparseApplications/Lift.lean#L104) · [`SparseApplications.sparse_curve`](../../box-congruences-and-moments/lean/BeyondBox/SparseApplications/Windows.lean#L48) · [`SparseApplications.cubics`](../../box-congruences-and-moments/lean/BeyondBox/SparseApplications/Cubics.lean#L36) · [`SparseApplications.Cylinder.cubic`](../../box-congruences-and-moments/lean/BeyondBox/SparseApplications/Sharp.lean#L40) · [`SparseApplications.Weighted.digits_from_height`](../../box-congruences-and-moments/lean/BeyondBox/SparseApplications/MeasuredInput.lean#L39) · [`SparseApplications.Projection.from_height`](../../box-congruences-and-moments/lean/BeyondBox/SparseApplications/Application.lean#L24)

<a id="step-resultant"></a>

### Ch. 3 · Elimination · Ordinary resultant data

**Data to supply** · The elimination step takes ordinary projective resultant facts as input. The file separates those data from the transformations and degree estimates proved in this project.

[Paper source](../paper/sections/curve-valuation.tex#L268) · [`Eliminant.Family.Projection`](../../box-congruences-and-moments/lean/BeyondBox/Eliminant/Ordinary.lean#L47)

<a id="step-relation"></a>

### Ch. 3 · Elimination · Extract a relation

**Conditional proof** · Transform a family of equations while preserving the weighted cost. Cleared contacts and independent variations produce a controlled relation carrying a nonconstant polynomial path.

Uses [Simultaneous contact orders](#step-contacts) · [Ordinary resultant data](#step-resultant)

[Paper source](../paper/sections/curve-valuation.tex#L15) · [`Eliminant.invariance`](../../box-congruences-and-moments/lean/BeyondBox/Eliminant/Weight.lean#L39) · [`Eliminant.alternative`](../../box-congruences-and-moments/lean/BeyondBox/Eliminant/Alternative.lean#L40) · [`Size.Source.curve`](../../box-congruences-and-moments/lean/BeyondBox/Size/Source.lean#L67)

<a id="step-series"></a>

### Ch. 3 · Valuations · Control coefficients after normalization

**Lean proof** · Test integral coefficients after substitution into formal series. A surviving coefficient and a controlled choice among marked discs give the estimates used on the normalization.

[Paper source](../paper/sections/series.tex#L1) · [`Series.detects`](../../box-congruences-and-moments/lean/BeyondBox/Series/Reduction.lean#L21) · [`Series.survives`](../../box-congruences-and-moments/lean/BeyondBox/Series/Reduction.lean#L44) · [`Discs.Marks.pick`](../../box-congruences-and-moments/lean/BeyondBox/Discs/Weights.lean#L83)

<a id="step-osculate"></a>

### Ch. 3 · Paths · Bound exceptional starting points

**Lean proof** · A finite osculation test bounds bad starts with a separate allowance for singularities. At a chosen parameter the specified valuation and normalization data rule out an inexact contact.

Uses [Exceptional loci on a grid](#step-jacobian)

[Paper source](../paper/sections/osculation.tex#L1) · [`Osculation.path_free`](../../box-congruences-and-moments/lean/BeyondBox/Osculation/Conclusion.lean#L41) · [`Osculation.impossible`](../../box-congruences-and-moments/lean/BeyondBox/Osculation/Parameter.lean#L51)

<a id="step-plane-data"></a>

### Ch. 3 · Models · Family and deformation data

**Data to supply** · The normalization, specialization of components, compactification, resolution and compatible local charts must realize the same family. Lean requires these data explicitly.

Uses [Geometric data for each support](#step-models) · [Ordinary resultant data](#step-resultant)

[Paper source](../paper/sections/plane-global.tex#L140) · [`PlaneGlobal.Geometry`](../../box-congruences-and-moments/lean/BeyondBox/PlaneGlobal/Projection.lean#L23) · [`PlaneDeformation.Geometry`](../../box-congruences-and-moments/lean/BeyondBox/PlaneDeformation/Main.lean#L25) · [`PlaneDeformation.Atlas`](../../box-congruences-and-moments/lean/BeyondBox/PlaneDeformation/Atlas.lean#L38) · [`PlaneDeformation.Digits.Lens`](../../box-congruences-and-moments/lean/BeyondBox/PlaneDeformation/ProjectionSeries.lean#L47)

<a id="step-flags"></a>

### Ch. 3 · Degeneration · Local contact on the special fibre

**Conditional proof** · Normalize the moving component and derive the Laurent order bounds. Excess contact leaves only boundedly many starts under the projective resultant input.

Uses [Family and deformation data](#step-plane-data) · [Bound exceptional starting points](#step-osculate)

[Paper source](../paper/sections/curve-valuation.tex#L236) · [`CurveValuation.Geometric.osculation`](../../box-congruences-and-moments/lean/BeyondBox/CurveValuation/Local.lean#L30) · [`FibreFamily.Laurent.local_bound`](../../box-congruences-and-moments/lean/BeyondBox/FibreFamily/Application.lean#L43)

<a id="step-plane"></a>

### Ch. 3 · Main · Area estimate on path-free plane curves

**Conditional proof** · Freeze the coefficients and pass from vanishing of the determinant to excessive contact on a component. The exceptional points are bounded by elimination. The regular bound then transfers to two doubling sets using the Green–Ruzsa covering theorem.

Uses [Family and deformation data](#step-plane-data) · [Control coefficients after normalization](#step-series) · [Bound exceptional starting points](#step-osculate) · [Truncated height inequality](#step-height) · [Local contact on the special fibre](#step-flags) · [Proper coset progressions](#step-cosets)

[Paper source](../paper/sections/plane-global.tex#L37) · [`PlaneGlobal.exclude`](../../box-congruences-and-moments/lean/BeyondBox/PlaneGlobal/Main.lean#L22) · [`PlaneDeformation.strict`](../../box-congruences-and-moments/lean/BeyondBox/PlaneDeformation/Main.lean#L59) · [`PlaneEstimate.area`](../../box-congruences-and-moments/lean/BeyondBox/PlaneEstimate/Main.lean#L24)

<a id="step-expansion"></a>

### Ch. 3 · Consequence · Expansion outside affine compositions

**Conditional proof** · Select a binary restriction that is outside the classified exceptional slices. Apply the area estimate to its regular fibres and sum the level sets.

Uses [Area estimate on path-free plane curves](#step-plane)

[Paper source](../paper/sections/plane-estimate.tex#L88) · [`ExpansionReduction.expansion_of_plane`](../../box-congruences-and-moments/lean/BeyondBox/ExpansionReduction/Main.lean#L82) · [`PlaneEstimate.full_expansion`](../../box-congruences-and-moments/lean/BeyondBox/PlaneEstimate/Main.lean#L32)

<a id="step-surface"></a>

### Ch. 3 · Consequence · Structured sections of a surface

**Conditional proof** · Use the plane estimate and the specified classical geometry to bound the nonlinear slices. The result permits an arbitrary third set outside the displayed exceptional family.

Uses [Area estimate on path-free plane curves](#step-plane)

[Paper source](../paper/sections/structured-energy.tex#L211) · [`StructuredEnergy.plane_under_estimate`](../../box-congruences-and-moments/lean/BeyondBox/StructuredEnergy/Consequences.lean#L31) · [`StructuredEnergy.surface_under_estimate`](../../box-congruences-and-moments/lean/BeyondBox/StructuredEnergy/Consequences.lean#L46)

<a id="step-mixedenergy"></a>

### Ch. 3 · Open · Mixed multiplicative energy

**Open scope** · The proposed energy estimate for one structured input and an arbitrary comparison set remains open. A single large fibre cannot decide it.

[Paper source](../paper/BeyondBoxCongruences.tex#L552)

<a id="step-one"></a>

### Ch. 3 · Conditional reduction · One structured input

**Conditional proof** · Combine the plane bound with the mixed energy estimate for the given first set. Compare squared multiplicities across all power cosets. The inverse-set example identifies the obstruction.

Uses [Area estimate on path-free plane curves](#step-plane) · [Mixed multiplicative energy](#step-mixedenergy)

[Paper source](../paper/sections/structured-energy.tex#L68) · [`StructuredEnergy.one_structured`](../../box-congruences-and-moments/lean/BeyondBox/StructuredEnergy/One.lean#L126) · [`StructuredEnergy.ratio_inverse`](../../box-congruences-and-moments/lean/BeyondBox/StructuredEnergy/Ratio.lean#L25)

<a id="step-hecke"></a>

### Ch. 3 · Hypotheses · Critical-line control for the Gaussian case

**Data to supply** · The special example takes Hecke GRH, a critical-line bound and the shifted Mellin formula. GRH itself is conjectural.

[Paper source](../paper/sections/structured-energy.tex#L118) · [`StructuredEnergy.HeckeGRH`](../../box-congruences-and-moments/lean/BeyondBox/StructuredEnergy/Hecke.lean#L40) · [`StructuredEnergy.ChandeeEstimate`](../../box-congruences-and-moments/lean/BeyondBox/StructuredEnergy/Hecke.lean#L46) · [`StructuredEnergy.MellinShift`](../../box-congruences-and-moments/lean/BeyondBox/StructuredEnergy/Hecke.lean#L54) · [Research reference](https://arxiv.org/abs/0906.4177)

<a id="step-gaussian"></a>

### Ch. 3 · Example · Balanced Gaussian progressions

**Conditional proof** · For a balanced Gaussian progression, use the ray series and a shifted Mellin integral to control the mixed energy. The proof uses neither a plane estimate nor a general mixed-energy hypothesis.

Uses [Critical-line control for the Gaussian case](#step-hecke)

[Paper source](../paper/sections/structured-energy.tex#L141) · [`StructuredEnergy.gaussian_uniform`](../../box-congruences-and-moments/lean/BeyondBox/StructuredEnergy/Gaussian.lean#L83) · [Research reference](https://arxiv.org/abs/0906.4177)


<a id="chapter-4"></a>

## 4. Quadratic differences and gaps

[Jump to the chapter list](#find-a-proof)

<a id="step-mertens"></a>

### Ch. 4 · Input · Reciprocal primes

**Research input** · Use the explicit Mertens estimate of Dusart with the endpoint convention in the prime bins. Partial summation and the subsequent bin estimates are proved in Lean.

[Paper source](../paper/sections/finitefourier.tex#L16) · [`Pairs.PrimeBins.Mertens`](../../box-congruences-and-moments/lean/BeyondBox/Pairs/PrimeBins.lean#L44) · [Research reference](https://arxiv.org/pdf/1002.0442#page=10)

<a id="step-mean"></a>

### Ch. 4 · Input · Mean value for prime factors

**Research input** · The tail argument uses the mean-value estimate of Chan, Koymans, Pagano and Sofos. Its support and level conditions must hold for the sequence in the application.

[Paper source](../paper/sections/rows.tex#L133) · [`Pairs.Tail.Mean`](../../box-congruences-and-moments/lean/BeyondBox/Tail/Mean.lean#L27) · [Research reference](https://arxiv.org/pdf/2402.08710#page=3)

<a id="step-smooth"></a>

### Ch. 4 · Smoothing · Divisor smoothing

**Conditional proof** · Average over choices of divisors inside independent prime bins. Control the zero frequency separately and pass from the finite sums to the limiting smoothing estimate.

Uses [Reciprocal primes](#step-mertens)

[Paper source](../paper/sections/finitefourier.tex#L1) · [`Pairs.PrimeBins.divisor_smoothing`](../../box-congruences-and-moments/lean/BeyondBox/Pairs/B03.lean#L47)

<a id="step-rectangles"></a>

### Ch. 4 · Rational arcs · Products in a short rational arc

**Conditional proof** · Split the rational approximation into sectors, control long rectangles by complete periods and sum the remaining rows with a variance bound. Truncation preserves the product condition.

Uses [Divisor smoothing](#step-smooth) · [Mean value for prime factors](#step-mean)

[Paper source](../paper/BeyondBoxCongruences.tex#L639) · [`Pairs.Dilation.rational`](../../box-congruences-and-moments/lean/BeyondBox/Dilation/Anchored.lean#L52)

<a id="step-pairs"></a>

### Ch. 4 · Pair statistics · Pair correlation below type three

**Conditional proof** · Approximate the coefficient by a rational at the needed scale. Splitting into the same-parity factors of a difference of squares produces the ordered pair law for irrationality exponent less than three. The hypotheses are the two analytic inputs upstream.

Uses [Products in a short rational arc](#step-rectangles)

[Paper source](../paper/BeyondBoxCongruences.tex#L665) · [`Pairs.Limit.heath_brown`](../../box-congruences-and-moments/lean/BeyondBox/Limit/HeathBrown.lean#L73) · [`Pairs.Limit.conjecture_one`](../../box-congruences-and-moments/lean/BeyondBox/Limit/Conjecture.lean#L57) · [`Pairs.Limit.pair_correlation`](../../box-congruences-and-moments/lean/BeyondBox/Limit/Quadratic.lean#L68) · [Research reference](https://arxiv.org/pdf/0904.0714#page=2)

<a id="step-truelsen"></a>

### Ch. 4 · Divisors · Consecutive residue targets

**Conditional proof** · Sum the congruence count over the specified signed residue window. The exact residue bijection and the grid normalization recover the asymptotic in Truelsen’s Conjecture 2.2 under the two analytic inputs.

Uses [Products in a short rational arc](#step-rectangles)

[Paper source](../paper/sections/quadratic.tex#L1) · [`Pairs.Limit.Restricted.truelsen`](../../box-congruences-and-moments/lean/BeyondBox/Limit/Truelsen.lean#L67) · [Research reference](https://arxiv.org/pdf/0908.4389#page=6)

<a id="step-units"></a>

### Ch. 4 · Input · Unit modular rectangles

**Research input** · Use Shparlinski’s estimate for a unit modular hyperbola on a rectangle. The project takes the stated specialization in the unit case.

[Paper source](../paper/sections/drift.tex#L47) · [`Pairs.Hyperbola.UnitEstimate`](../../box-congruences-and-moments/lean/BeyondBox/Hyperbola/Unit.lean#L27) · [Research reference](https://arxiv.org/pdf/1103.2879#page=14)

<a id="step-necessary"></a>

### Ch. 4 · Necessity · Large convergent jumps

**Lean proof** · A sufficiently close rational approximation leaves an empty annulus. Repeated large jumps force the stated divergence and yield the necessary continued-fraction condition.

[Paper source](../paper/sections/criterion.tex#L41) · [`Pairs.Endpoint.divergence`](../../box-congruences-and-moments/lean/BeyondBox/Endpoint/Obstruction.lean#L62) · [`Pairs.Endpoint.Centered.condition`](../../box-congruences-and-moments/lean/BeyondBox/Endpoint/Obstruction.lean#L43)

<a id="step-criterion"></a>

### Ch. 4 · Main · Continued-fraction criterion

**Conditional proof** · Treat exceptional labels separately and compare the others to the grid predicted by a convergent. The criterion combines this sufficiency argument with the unconditional necessity argument.

Uses [Products in a short rational arc](#step-rectangles) · [Large convergent jumps](#step-necessary) · [Unit modular rectangles](#step-units)

[Paper source](../paper/sections/criterion.tex#L11) · [`Pairs.Endpoint.criterion`](../../box-congruences-and-moments/lean/BeyondBox/Endpoint/Criterion.lean#L53)

<a id="step-shiu"></a>

### Ch. 4 · Input · Short sums of multiplicative weights

**Research input** · Use the ordinary interval estimate recorded by Nair and Tenenbaum for the nonnegative weights that arise on rejected rows.

[Paper source](../paper/sections/thin.tex#L5) · [`Pairs.Thin.Shiu`](../../box-congruences-and-moments/lean/BeyondBox/Thin/Shiu.lean#L50) · [Research reference](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf#page=1)

<a id="step-thin"></a>

### Ch. 4 · Main · Arcs shorter by logarithmic factors

**Conditional proof** · Keep the least eligible transferable prime. Control the rejected rows with short sums, smooth the divisor weights and squeeze the sharp windows. The argument is uniform through a factor of (log N)^(1/2−ρ).

Uses [Products in a short rational arc](#step-rectangles) · [Short sums of multiplicative weights](#step-shiu)

[Paper source](../paper/sections/thin.tex#L23) · [`Pairs.Thin.product`](../../box-congruences-and-moments/lean/BeyondBox/Windows/Jordan.lean#L70) · [`Pairs.Thin.quadratic`](../../box-congruences-and-moments/lean/BeyondBox/Windows/Quadratic.lean#L57) · [`Pairs.Thin.minimum`](../../box-congruences-and-moments/lean/BeyondBox/Windows/Gap.lean#L45) · [`Pairs.Targets.consecutive`](../../box-congruences-and-moments/lean/BeyondBox/Targets/Consecutive.lean#L29)

<a id="step-counter"></a>

### Ch. 4 · Higher correlations · Pair statistics and the fourth correlation

**Lean proof** · A Cantor construction enforces offset recurrence while excluding too-close rational approximations. A repeated cluster violates the fourth correlation in equation (1.5) of Rudnick, Sarnak and Zaharescu. This construction has dimension 3/4.

[Paper source](../paper/sections/rsz.tex#L1) · [`Pairs.Correlation.Cantor.rsz`](../../box-congruences-and-moments/lean/BeyondBox/Avoid/Counterexample.lean#L59) · [`Pairs.Correlation.Cantor.three_quarters`](../../box-congruences-and-moments/lean/BeyondBox/Dimension/Exact.lean#L72) · [Research reference](https://www.math.tau.ac.il/~rudnick/papers/rsz.pdf#page=2)

<a id="step-variance"></a>

### Ch. 4 · Moments · Variance of quadratic differences

**Lean proof** · Integrate over the coefficient and classify two hits by their common divisor. A cutoff for repeated approximations controls rare clusters more sharply than the basic divisor bound.

[Paper source](../paper/sections/metric.tex#L26) · [`Pairs.Variance.bound`](../../box-congruences-and-moments/lean/BeyondBox/Variance/Covariance.lean#L24) · [`Pairs.Variance.squares`](../../box-congruences-and-moments/lean/BeyondBox/Variance/Squares.lean#L38) · [`Pairs.Variance.thin_bound`](../../box-congruences-and-moments/lean/BeyondBox/Truncation/Tail.lean#L24)

<a id="step-almost"></a>

### Ch. 4 · Metric convergence · Almost every coefficient

**Lean proof** · Apply the variance bounds on a mesh, sum the exceptional measures and interpolate between consecutive sizes and widths. The ordered law follows by subtracting the diagonal and controlling endpoints.

Uses [Variance of quadratic differences](#step-variance)

[Paper source](../paper/sections/metric.tex#L7) · [`Pairs.Spectrum.metric_and_ordered`](../../box-congruences-and-moments/lean/BeyondBox/MetricLaw/Uniform.lean#L65) · [`Pairs.Spectrum.upper_dimension`](../../box-congruences-and-moments/lean/BeyondBox/Gauge/Dimension.lean#L62)

<a id="step-simul"></a>

### Ch. 4 · Joint statement · Ordinary pairs together with fourth-order failure

**Lean proof** · Remove exceptional sets of dimension below 3/4, retaining dimension 3/4. The ordinary pair law holds for every admissible continuous test, and centered pairs have the expected count at every positive exponent below 6/5.

Uses [Pair statistics and the fourth correlation](#step-counter) · [Almost every coefficient](#step-almost)

[Paper source](../paper/sections/rsz.tex#L157) · [`Pairs.Spectrum.Ordinary.two`](../../box-congruences-and-moments/lean/BeyondBox/Ordinary/Simultaneous.lean#L27) · [`Pairs.Spectrum.simultaneous_result`](../../box-congruences-and-moments/lean/BeyondBox/Ordinary/Simultaneous.lean#L61)

<a id="step-multiplicity"></a>

### Ch. 4 · Alternative construction · Repeated squares on rational grids

**Lean proof** · Count repeated square residues in families of rational grids. Cover the limsup from above and construct a nested family from below. The dimension calculation survives imposing the stated pair laws.

Uses [Almost every coefficient](#step-almost)

[Paper source](../paper/sections/rsz.tex#L191) · [`Pairs.Multiplicity.dimension`](../../box-congruences-and-moments/lean/BeyondBox/Mechanism/Exact.lean#L76) · [`Pairs.Multiplicity.with_pair_laws`](../../box-congruences-and-moments/lean/BeyondBox/Mechanism/Exact.lean#L81)

<a id="step-mtp"></a>

### Ch. 4 · Input · Mass transference on rational grids

**Research input** · Beresnevich and Velani, Theorem 2, supplies the one-dimensional transfer from enlarged rational intervals to positive Hausdorff measure for the required gauge.

[Paper source](../paper/sections/metric.tex#L182) · [`Pairs.Spectrum.RationalTransfer`](../../box-congruences-and-moments/lean/BeyondBox/Obstruction/Transfer.lean#L35) · [Research reference](https://arxiv.org/pdf/math/0412141#page=7)

<a id="step-spectrum"></a>

### Ch. 4 · Exact dimension · Dimension at a prescribed threshold

**Conditional proof** · For 0 < t < 2, combine the exceptional covering with rational obstructions and the gauge lower bound. The dimension is 2t/(2+t), including either prescribed behavior at the threshold itself.

Uses [Almost every coefficient](#step-almost) · [Mass transference on rational grids](#step-mtp)

[Paper source](../paper/sections/metric.tex#L151) · [`Pairs.Spectrum.scale_spectrum`](../../box-congruences-and-moments/lean/BeyondBox/Obstruction/Dimension.lean#L68)

<a id="step-frequencies"></a>

### Ch. 4 · Fourier control · Prefix estimates for two lists

**Lean proof** · Control the product sums and the increments of differences of squares. Apply partial summation to the frequency prefixes before estimating a maximum in two variables.

[Paper source](../paper/sections/centers.tex#L162) · [`Pairs.Centers.Admissible.first`](../../box-congruences-and-moments/lean/BeyondBox/Centers/First.lean#L29) · [`Pairs.Centers.Admissible.level`](../../box-congruences-and-moments/lean/BeyondBox/Centers/Level.lean#L29) · [`FrequencyWeights.weighted_prefix`](../../box-congruences-and-moments/lean/BeyondBox/FrequencyWeights/Prefix.lean#L51)

<a id="step-centers"></a>

### Ch. 4 · Main · A fixed coefficient and moving centers

**Lean proof** · Combine interval polynomials, two dyadic maximal bounds and covers at each scale. When the irrationality exponent is two, the exceptional centers at 11/10 have dimension at most 2/11.

Uses [Prefix estimates for two lists](#step-frequencies)

[Paper source](../paper/BeyondBoxCongruences.tex#L795) · [`Pairs.Centers.almost_all_centers`](../../box-congruences-and-moments/lean/BeyondBox/Centers/Rates.lean#L44) · [`Pairs.Centers.uniform_centers`](../../box-congruences-and-moments/lean/BeyondBox/Centers/Uniform.lean#L35) · [`Pairs.Centers.centers_dimension`](../../box-congruences-and-moments/lean/BeyondBox/Centers/Dimension.lean#L36) · [`Pairs.Centers.eleven_tenths_centers`](../../box-congruences-and-moments/lean/BeyondBox/Centers/Eleven.lean#L46)

<a id="step-obstruction"></a>

### Ch. 4 · Converse · Failure at every center

**Lean proof** · Good rational approximations place the entire list near a grid. Choose a symmetric test that sees a forbidden gap or excess. The endpoint statement needs the specified finite lower limit.

[Paper source](../paper/sections/moving-obstruction.tex#L88) · [`MovingObstruction.centers_converse`](../../box-congruences-and-moments/lean/BeyondBox/MovingObstruction/Main.lean#L48) · [`MovingObstruction.exponent_eq_reduced`](../../box-congruences-and-moments/lean/BeyondBox/MovingObstruction/Reduced.lean#L61)

<a id="step-delta"></a>

### Ch. 4 · Input · Mean of Hooley’s divisor function

**Research input** · Use the upper mean estimate of de la Bretèche and Tenenbaum, Theorem 1.1, with the logarithmic factor retained.

[Paper source](../paper/sections/hooley.tex#L20) · [`Hooley.Mean`](../../box-congruences-and-moments/lean/BeyondBox/Hooley/Transfer.lean#L25) · [Research reference](https://tenenb.perso.math.cnrs.fr/PPP/MeanDeltaUp.pdf#page=2)

<a id="step-families"></a>

### Ch. 4 · Input · Multiplicative weights on families

**Research input** · Chan, Koymans, Pagano and Sofos, Theorem 1.9, gives a weighted upper bound. The Lean proof specializes it to the required finite family with density 1/d.

[Paper source](../paper/sections/hooley.tex#L58) · [`Hooley.Families`](../../box-congruences-and-moments/lean/BeyondBox/Hooley/Main.lean#L30) · [Research reference](https://research-explorer.ista.ac.at/download/19363/20889/2025_JourNumberTheory_Chan.pdf#page=5)

<a id="step-hooley"></a>

### Ch. 4 · Upper bound · An upper estimate at all centers

**Conditional proof** · Control small products by a harmonic weight and apply the family bound at larger products. This gives the expected order times a power of a double logarithm, insufficient for an asymptotic.

Uses [Mean of Hooley’s divisor function](#step-delta) · [Multiplicative weights on families](#step-families)

[Paper source](../paper/sections/hooley.tex#L188) · [`Hooley.upper`](../../box-congruences-and-moments/lean/BeyondBox/Hooley/Main.lean#L164) · [`Hooley.Families.finite`](../../box-congruences-and-moments/lean/BeyondBox/Hooley/Main.lean#L44)

<a id="step-char"></a>

### Ch. 4 · Input · Character prefixes

**Data to supply** · Lean accepts the square-root prefix bound for each divisor modulus. Its deduction from Dirichlet GRH is external.

[Paper source](../paper/sections/common-frequency.tex#L151) · [`CommonFrequency.CharBound`](../../box-congruences-and-moments/lean/BeyondBox/CommonFrequency/Operator.lean#L27) · [Research reference](https://arxiv.org/pdf/math/9903196)

<a id="step-common"></a>

### Ch. 4 · Fourier identity · One frequency for all target pairs

**Lean proof** · Keep the signs until orthogonality forces a collision. Completion in the first coordinate and target gives uniform bounds, including a finite test for digit selection.

[Paper source](../paper/sections/common-frequency.tex#L91) · [`CommonFrequency.unconditional`](../../box-congruences-and-moments/lean/BeyondBox/CommonFrequency/Average.lean#L79) · [`CommonFrequency.signed_uniform`](../../box-congruences-and-moments/lean/BeyondBox/CommonFrequency/SignedFlags.lean#L80) · [`CommonFrequency.digit_test`](../../box-congruences-and-moments/lean/BeyondBox/CommonFrequency/Center.lean#L23)

<a id="step-translate2"></a>

### Ch. 4 · Exceptions · Two translated windows

**Conditional proof** · Control selected frequencies by class energy. The error persists under small translations. The uniform result keeps both arithmetic inputs.

Uses [One frequency for all target pairs](#step-common) · [Character prefixes](#step-char) · [The earlier box comparison](#step-box)

[Paper source](../paper/sections/common-frequency.tex#L225) · [`CommonFrequency.subset_average`](../../box-congruences-and-moments/lean/BeyondBox/CommonFrequency/Strong.lean#L44) · [`CommonFrequency.uniform_eventually`](../../box-congruences-and-moments/lean/BeyondBox/CommonFrequency/Uniform.lean#L64)

<a id="step-digits"></a>

### Ch. 4 · Construction · Bounded digits and the centered law

**Lean proof** · Prune the bad continued-fraction windows. Each remaining address determines an actual coefficient, and a mass estimate controls the dimension.

Uses [One frequency for all target pairs](#step-common)

[Paper source](../paper/sections/digit-path.tex#L126) · [`DigitPath.centre_zero`](../../box-congruences-and-moments/lean/BeyondBox/DigitPath/Main.lean#L24) · [`DigitPath.selected_law`](../../box-congruences-and-moments/lean/BeyondBox/DigitPath/Main.lean#L33)

<a id="step-adjacent"></a>

### Ch. 4 · Obstruction · Adjacent weights change the variance

**Lean proof** · Calculate the contribution of adjacent weights. The lower bound for the weighted perturbation leaves the unweighted case open.

[Paper source](../paper/sections/adjacent-weights.tex#L119) · [`AdjacentWeights.eventual_obstruction`](../../box-congruences-and-moments/lean/BeyondBox/AdjacentWeights/Perturb.lean#L98)

<a id="step-pell"></a>

### Ch. 4 · Circle · Circular minimum gaps

**Lean proof** · A balanced Pell denominator can be written as a difference of two squares. The norm obstruction respects the excluded residue class modulo four and the construction gives order N⁻².

[Paper source](../paper/sections/pell-gaps.tex#L205) · [`PellGaps.one_difference`](../../box-congruences-and-moments/lean/BeyondBox/PellGaps/Main.lean#L24) · [`PellGaps.Quad.circle`](../../box-congruences-and-moments/lean/BeyondBox/PellGaps/Path.lean#L56) · [`PellGaps.sqrt_two`](../../box-congruences-and-moments/lean/BeyondBox/PellGaps/Main.lean#L34) · [`PellGaps.third_root_two`](../../box-congruences-and-moments/lean/BeyondBox/PellGaps/Main.lean#L44)

<a id="step-billiard"></a>

### Ch. 4 · Spectrum · Two simultaneous differences

**Lean proof** · Balance the factors of the numerator and denominator simultaneously. The ordered rectangular spectrum has the subpower loss in general and order 1/N in the stated norm-two family.

[Paper source](../paper/sections/double-pell.tex#L149) · [`DoublePell.billiard_quadratic`](../../box-congruences-and-moments/lean/BeyondBox/DoublePell/Scope.lean#L59) · [`DoublePell.billiard_norm_two_shape`](../../box-congruences-and-moments/lean/BeyondBox/DoublePell/Scope.lean#L67)

<a id="step-ballot"></a>

### Ch. 4 · Input · A ballot probability

**Research input** · Apply the strict ballot bound of Addario-Berry and Reed, Theorem 1, to keep prefixes of the chosen prime counts under control.

[Paper source](../paper/sections/billiard-table.tex#L46) · [`BilliardTable.StrictBallot`](../../box-congruences-and-moments/lean/BeyondBox/BilliardTable/Ballot.lean#L34) · [Research reference](https://problab.ca/louigi/papers/ballot.pdf#page=3)

<a id="step-ford"></a>

### Ch. 4 · Input · Multiplication-table upper bound

**Research input** · Ford’s Corollary 2 bounds the number of distinct products. The proof uses the logarithmic factor that distinguishes the two iterated-log thresholds.

[Paper source](../paper/sections/billiard-law.tex#L42) · [`BilliardLaw.FordCorollaryTwo`](../../box-congruences-and-moments/lean/BeyondBox/BilliardLaw/Ford.lean#L20) · [`BilliardLaw.FordUpper`](../../box-congruences-and-moments/lean/BeyondBox/BilliardLaw/Defs.lean#L45) · [Research reference](https://arxiv.org/pdf/math/0401223#page=6)

<a id="step-tables"></a>

### Ch. 4 · Product counts · A large controlled multiplication table

**Conditional proof** · Keep products with restricted prime counts and control repetitions. The lower estimate also counts coprime pairs. Ford gives the matching upper order.

Uses [Reciprocal primes](#step-mertens) · [A ballot probability](#step-ballot) · [Multiplication-table upper bound](#step-ford)

[Paper source](../paper/sections/billiard-table.tex#L138) · [`BilliardTable.tables_of_strict`](../../box-congruences-and-moments/lean/BeyondBox/BilliardTable/Main.lean#L22) · [`BilliardLaw.billiard_table_cardinality`](../../box-congruences-and-moments/lean/BeyondBox/BilliardLaw/Main.lean#L31)

<a id="step-law"></a>

### Ch. 4 · Lower envelope · Metric gap criterion

**Conditional proof** · Sieve both coordinates in a unimodular chart and apply the second moment. Rational dilations promote positive measure to full measure. This gives the infinitely-often prediction (13) of Aistleitner, El-Baz and Munsch.

Uses [A large controlled multiplication table](#step-tables)

[Paper source](../paper/sections/billiard-law.tex#L30) · [`BilliardLaw.billiard_criterion`](../../box-congruences-and-moments/lean/BeyondBox/BilliardLaw/Main.lean#L49) · [`BilliardLaw.billiard_prediction13`](../../box-congruences-and-moments/lean/BeyondBox/BilliardLaw/Main.lean#L66) · [Research reference](https://arxiv.org/pdf/2108.02227#page=7)

<a id="step-miss"></a>

### Ch. 4 · Open · Upper envelope

**Open scope** · The second moment does not quantify the probability of missing every admissible fraction on a whole block of scales. Prediction (14) remains open here.

Uses [Metric gap criterion](#step-law)

[Paper source](../paper/BeyondBoxCongruences.tex#L891)


<a id="chapter-5"></a>

## 5. Moments and local laws

[Jump to the chapter list](#find-a-proof)

<a id="step-chartmom"></a>

### Ch. 5 · Geometry · Resolution and graph data

**Data to supply** · Supply a log resolution frame for a homogeneous log canonical hypersurface of degree equal to the ambient dimension. Counting also requires the progression cover, the small-range models, affine graph models and compatible heights.

Uses [Geometric data for each support](#step-models)

[Paper source](../paper/sections/moment-geometry.tex#L191) · [`PowerJets.ResolutionInput`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Chart.lean#L65) · [`PowerJets.Frame`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Chart.lean#L45) · [`MomentGeometry.SmallModels`](../../box-congruences-and-moments/lean/BeyondBox/MomentGeometry/Models.lean#L46) · [`MomentGeometry.LargeInput`](../../box-congruences-and-moments/lean/BeyondBox/MomentGeometry/Large.lean#L80) · [`MomentGeometry.Arithmetic.Packing`](../../box-congruences-and-moments/lean/BeyondBox/MomentGeometry/Samples.lean#L169) · [`MomentGeometry.Arithmetic.LargeCase`](../../box-congruences-and-moments/lean/BeyondBox/MomentGeometry/Large.lean#L38) · [`MomentGeometry.Arithmetic.LargeModels`](../../box-congruences-and-moments/lean/BeyondBox/MomentGeometry/Large.lean#L29)

<a id="step-jets-ref"></a>

### Ch. 5 · Input · Jet-flatness for power sums

**Research input** · Davidson and Wooley, Theorems 1.8 and 1.9(ii) with Lemma 2.3, give the input for the coordinate map. For consecutive degrees at the critical dimension the sum of the coefficients must be nonzero.

[Paper source](../paper/sections/power-jets.tex#L36) · [`PowerJets.DavidsonWooley`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Power.lean#L31) · [`PowerJets.FlatJets`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Jets.lean#L43) · [Research reference](https://hexagonmath.org/pdf/2612.01303v1#page=5)

<a id="step-jets-test"></a>

### Ch. 5 · Input · Jet criterion for a hypersurface

**Research input** · Use Mustaţă’s Theorem 0.1 in the equivalent local integrability formulation. Jets of length m have index m − 1 in the dimension formula.

[Paper source](../paper/sections/power-jets.tex#L43) · [`PowerJets.JetCriterion`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Criterion.lean#L31) · [`PowerJets.LogCanonical`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Criterion.lean#L25) · [Research reference](https://arxiv.org/pdf/math/0102201)

<a id="step-jet-product"></a>

### Ch. 5 · Algebra · From the jet map to the product

**Conditional proof** · For product order at least m, distribute m units of contact across the factors. In the coordinate jet space each profile cuts out m independent coordinates. Flatness preserves the lower bound on codimension after pullback.

Uses [Jet-flatness for power sums](#step-jets-ref) · [Jet criterion for a hypersurface](#step-jets-test)

[Paper source](../paper/sections/power-jets.tex#L6) · [`PowerJets.vanishing_prod`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Locus.lean#L59) · [`PowerJets.product_codim`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Locus.lean#L79) · [`PowerJets.product_lc`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Criterion.lean#L35) · [`PowerJets.powers_flat`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Power.lean#L50)

<a id="step-jet-chart"></a>

### Ch. 5 · Charts · Logarithmic chart on each power-sum arc

**Conditional proof** · Use homogeneity of the product and the log resolution premise. Taking the determinant of the change of local coordinates gives the log chart. Regularity at infinity bounds the degree of its numerator.

Uses [From the jet map to the product](#step-jet-product) · [Resolution and graph data](#step-chartmom)

[Paper source](../paper/sections/power-jets.tex#L49) · [`PowerJets.Frame.chart`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Chart.lean#L70) · [`PowerJets.genericInput`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Main.lean#L25)

<a id="step-momcount"></a>

### Ch. 5 · Counts · Regular and exceptional solutions

**Conditional proof** · Choose an affine sample and charge extra contact by the row degree. Descend through subsets of variables to control exceptional solutions.

Uses [Resolution and graph data](#step-chartmom) · [Truncated height inequality](#step-height) · [Exceptional loci on a grid](#step-jacobian)

[Paper source](../paper/sections/moment-geometry.tex#L186) · [`MomentGeometry.Arithmetic.proposition_two`](../../box-congruences-and-moments/lean/BeyondBox/MomentGeometry/Large.lean#L71)

<a id="step-mapping"></a>

### Ch. 5 · Input · Specialization from characteristic zero

**Research input** · Vu, Wood and Wood, Theorem 1.1, provides specializations in unbounded characteristics preserving the required finite incidences.

[Paper source](../paper/BeyondBoxCongruences.tex#L1007) · [`ModularMoment.MappingIncidences`](../../box-congruences-and-moments/lean/BeyondBox/ModularMoment/Specialize.lean#L25) · [Research reference](https://arxiv.org/pdf/0711.4407)

<a id="step-mom"></a>

### Ch. 5 · Main · Modular mean values

**Conditional proof** · Orthogonality turns the moment into a weighted matching count. Each degree k costs max(1,Nᵏ/p). The cubic case gives the transition at the twelfth moment.

Uses [Regular and exceptional solutions](#step-momcount) · [Logarithmic chart on each power-sum arc](#step-jet-chart)

[Paper source](../paper/sections/power-jets.tex#L64) · [`PowerJets.modular`](../../box-congruences-and-moments/lean/BeyondBox/PowerJets/Main.lean#L41) · [`ModularMoment.theorem_A`](../../box-congruences-and-moments/lean/BeyondBox/ModularMoment/Application.lean#L32) · [`ModularMoment.sharp_from_models`](../../box-congruences-and-moments/lean/BeyondBox/ModularMoment/Application.lean#L48) · [`ModularMoment.cubic_from_models`](../../box-congruences-and-moments/lean/BeyondBox/ModularMoment/Application.lean#L58)

<a id="step-exact"></a>

### Ch. 5 · Application · Diameter-independent counts

**Conditional proof** · Specialize the coefficients and solutions at a sufficiently large prime and apply only the small range of the modular estimate.

Uses [Modular mean values](#step-mom) · [Specialization from characteristic zero](#step-mapping)

[Paper source](../paper/sections/modular-moment.tex#L135) · [`ModularMoment.exact_from_models`](../../box-congruences-and-moments/lean/BeyondBox/ModularMoment/Models.lean#L25)

<a id="step-sixth-open"></a>

### Ch. 5 · Question · Sixth moment for odd moduli

**Open scope** · The centered sixth-moment hypothesis for odd moduli remains open. The fixed-scale pair theorem in Chapter 4 takes a different route.

[Paper source](../paper/BeyondBoxCongruences.tex#L1055) · [`ModularMoment.Pair.CenteredSixth`](../../box-congruences-and-moments/lean/BeyondBox/ModularMoment/Period.lean#L25)

<a id="step-sixth"></a>

### Ch. 5 · Reduction · Centered sixth moments and quadratic pairs

**Conditional proof** · A separate open sixth-moment estimate for odd moduli would suffice for the indicated pair asymptotic.

Uses [Sixth moment for odd moduli](#step-sixth-open)

[Paper source](../paper/sections/modular-moment.tex#L320) · [`ModularMoment.Pair.heath_brown`](../../box-congruences-and-moments/lean/BeyondBox/ModularMoment/Conclusion.lean#L27)

<a id="step-kloosterman"></a>

### Ch. 5 · Input · Weil–Estermann estimate

**Research input** · Use the complete Kloosterman estimate in equation (1.4) of Blomer, Risager and Shparlinski.

[Paper source](../paper/sections/hyper-completion.tex#L104) · [`HyperCompletion.WeilEstermann`](../../box-congruences-and-moments/lean/BeyondBox/HyperCompletion/Base.lean#L66) · [Research reference](https://doi.org/10.1112/jlms.70291)

<a id="step-hyper"></a>

### Ch. 5 · Translations · Average over shifts of a hyperbola

**Conditional proof** · Complete the residue count and sum decreasing weights against signed prefixes. The classical and short-box inputs give separate variance estimates.

Uses [Weil–Estermann estimate](#step-kloosterman) · [The earlier box comparison](#step-box)

[Paper source](../paper/sections/hyper-translate.tex#L66) · [`HyperCompletion.short_of_strict`](../../box-congruences-and-moments/lean/BeyondBox/HyperCompletion/Main.lean#L159) · [`HyperTranslate.variance_weil`](../../box-congruences-and-moments/lean/BeyondBox/HyperTranslate/Main.lean#L28) · [`HyperTranslate.variance_boxes`](../../box-congruences-and-moments/lean/BeyondBox/HyperTranslate/Main.lean#L42)

<a id="step-xfer"></a>

### Ch. 5 · Test · Transfer to one center

**Conditional proof** · Choose the first convergent above a logarithmically enlarged cutoff. Either proposed moment criterion suffices. The signed route to 11/10 requires a saving on separated dilates.

Uses [Average over shifts of a hyperbola](#step-hyper)

[Paper source](../paper/sections/hyper-transfer.tex#L105) · [`HyperTransfer.count_asymptotic`](../../box-congruences-and-moments/lean/BeyondBox/HyperTransfer/Conclusion.lean#L71) · [`HyperTransfer.signed_transfer`](../../box-congruences-and-moments/lean/BeyondBox/HyperTransfer/Main.lean#L35)

<a id="step-multi"></a>

### Ch. 5 · Averages · Varying the multiplier

**Lean proof** · Separate primitive characters, sum direct moments and bound endpoint errors. Exceptional convergents can remain after averaging over multipliers.

[Paper source](../paper/sections/multiplier-moment.tex#L197) · [`MultiplierMoment.direct_bounds`](../../box-congruences-and-moments/lean/BeyondBox/MultiplierMoment/Direct.lean#L23) · [`MultiplierMoment.balanced_exceptions`](../../box-congruences-and-moments/lean/BeyondBox/MultiplierMoment/Balanced.lean#L144) · [`MultiplierMoment.normalized_projection`](../../box-congruences-and-moments/lean/BeyondBox/MultiplierMoment/Normalized.lean#L39)

<a id="step-twisted-input"></a>

### Ch. 5 · Input · Uniform twisted prefix estimate

**Data to supply** · Supply the square-root estimate with a subpower loss for each nonprincipal Dirichlet character and the stated range of real twists. The paper explains the implication from Dirichlet GRH outside Lean. GRH remains conjectural.

[Paper source](../paper/sections/multiplier-moment.tex#L230) · [`MultiplierMoment.TwistInput`](../../box-congruences-and-moments/lean/BeyondBox/MultiplierMoment/Twist.lean#L24)

<a id="step-twisted"></a>

### Ch. 5 · Variation · Maximal twisted sums

**Conditional proof** · Positive Fourier interpolation converts the twisted sum estimate to variation on disjoint intervals. Its GRH derivation remains external.

Uses [Varying the multiplier](#step-multi) · [Uniform twisted prefix estimate](#step-twisted-input)

[Paper source](../paper/sections/multiplier-moment.tex#L221) · [`MultiplierMoment.twisted_maximal`](../../box-congruences-and-moments/lean/BeyondBox/MultiplierMoment/Main.lean#L26) · [`MultiplierMoment.twisted_exceptions`](../../box-congruences-and-moments/lean/BeyondBox/MultiplierMoment/Main.lean#L30)

<a id="step-sieve"></a>

### Ch. 5 · Input · Linear sieve

**Research input** · Use the lower and upper dimension-one sieve with Mertens normalization.

[Paper source](../paper/sections/sparse-sieve.tex#L43) · [`SparseSieve.LowerSieve`](../../box-congruences-and-moments/lean/BeyondBox/SparseSieve/LinearSieve.lean#L41) · [`SparseSieve.UpperSieve`](../../box-congruences-and-moments/lean/BeyondBox/SparseSieve/LinearSieve.lean#L49) · [Research reference](https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf#page=3)

<a id="step-signed"></a>

### Ch. 5 · Equivalence · A signed test for Truelsen’s conjecture

**Conditional proof** · Preserve the primitive sign and sharp cutoff at the quarter scale. The lower sieve suffices for the equivalence. Neither side is proved for every multiplier.

Uses [Varying the multiplier](#step-multi) · [Linear sieve](#step-sieve)

[Paper source](../paper/sections/signed-test.tex#L171) · [`SignedTest.quarter_test`](../../box-congruences-and-moments/lean/BeyondBox/SignedTest/Main.lean#L92) · [`SignedTest.quarter_test_absolute`](../../box-congruences-and-moments/lean/BeyondBox/SignedTest/Main.lean#L96)

<a id="step-supply"></a>

### Ch. 5 · Denominators · Squarefree supply

**Conditional proof** · Count differences to exclude large squares and identify when nearby moduli produce the same target.

Uses [Linear sieve](#step-sieve)

[Paper source](../paper/sections/sparse-sieve.tex#L250) · [`SparseSieve.synthesis`](../../box-congruences-and-moments/lean/BeyondBox/SparseSieve/Main.lean#L24) · [`SparseSieve.shared_target`](../../box-congruences-and-moments/lean/BeyondBox/SparseSieve/Shared.lean#L68)

<a id="step-paths"></a>

### Ch. 5 · Selection · A coefficient for all close approximants

**Lean proof** · Control bad windows for every close approximant, prune the digit cylinders and pass to a path with a proved error bound.

Uses [Bounded digits and the centered law](#step-digits) · [Varying the multiplier](#step-multi)

[Paper source](../paper/sections/approx-path.tex#L241) · [`ApproxPath.all_approximants`](../../box-congruences-and-moments/lean/BeyondBox/ApproxPath/Main.lean#L15) · [`ApproxPath.four_digits`](../../box-congruences-and-moments/lean/BeyondBox/ApproxPath/Main.lean#L19)

<a id="step-universal"></a>

### Ch. 5 · Open · Every coefficient at scale 11/10

**Open scope** · Almost every center, most multipliers and a family of chosen coefficients each allow exceptions. The missing cancellation concerns the actual convergents of a given coefficient.

Uses [A fixed coefficient and moving centers](#step-centers) · [Transfer to one center](#step-xfer) · [A signed test for Truelsen’s conjecture](#step-signed) · [A coefficient for all close approximants](#step-paths)

[Paper source](../paper/BeyondBoxCongruences.tex#L1280)

<a id="step-curve"></a>

### Ch. 5 · Input · Curve bound and resolutions

**Data to supply** · Supply a uniform point estimate for curves, fixed resolutions, discrepancies and height data. Even the empty-boundary cases have these additional requirements.

Uses [Truncated height inequality](#step-height)

[Paper source](../paper/sections/sphere-caps.tex#L22) · [`SphereCaps.CurveBound`](../../box-congruences-and-moments/lean/BeyondBox/SphereCaps/Conditions.lean#L32) · [`SphereCaps.ComplexCurveBound`](../../box-congruences-and-moments/lean/BeyondBox/SphereCaps/Round.lean#L23)

<a id="step-caps"></a>

### Ch. 5 · Main · Lattice points in spherical caps

**Conditional proof** · The diagonal comparison confines exceptional tuples to curves. Separate circular and noncircular components and use uniform estimates.

Uses [Curve bound and resolutions](#step-curve)

[Paper source](../paper/sections/sphere-caps.tex#L18) · [`SphereCaps.spherical_caps`](../../box-congruences-and-moments/lean/BeyondBox/SphereCaps/Main.lean#L40) · [`SphereCaps.bourgain_rudnick`](../../box-congruences-and-moments/lean/BeyondBox/SphereCaps/Consequences.lean#L34)

<a id="step-bands"></a>

### Ch. 5 · Main · One band and a cover for two bands

**Conditional proof** · The one-band estimate applies for $d\ge3$ and uses projected agreement on a cone. In dimension four the two-band cover has sections of dimension at most two. Counting within both narrow bands is open.

Uses [Curve bound and resolutions](#step-curve)

[Paper source](../paper/sections/sphere-bands.tex#L24) · [`SphereBands.one_band_of_principal`](../../box-congruences-and-moments/lean/BeyondBox/SphereBands/Main.lean#L46) · [`SphereBands.two_band_cover`](../../box-congruences-and-moments/lean/BeyondBox/SphereBands/TwoBands.lean#L49)

<a id="step-restriction"></a>

### Ch. 5 · Applications · Restriction and polynomial bands

**Conditional proof** · Round tangent frequencies and apply Parseval for torus restriction. The polynomial band argument requires separate compatible resolutions for the Morse family.

Uses [One band and a cover for two bands](#step-bands)

[Paper source](../paper/sections/sphere-restriction.tex#L286) · [`SphereRestriction.torus_segment`](../../box-congruences-and-moments/lean/BeyondBox/SphereRestriction/Restriction.lean#L170) · [`SphereRestriction.torus_regular`](../../box-congruences-and-moments/lean/BeyondBox/SphereRestriction/Reparam.lean#L83) · [`SphereRestriction.polynomial_band`](../../box-congruences-and-moments/lean/BeyondBox/SphereRestriction/Main.lean#L28)

<a id="step-hughes"></a>

### Ch. 5 · Input · Prime estimate with variable start

**Research input** · Use the shifted prime estimate from Hughes, version 1, Theorems 12 and 36, retaining the allowed widths, starting points and uniformity. This is a preprint assumption.

[Paper source](../paper/sections/marked-threshold.tex#L52) · [`MarkedThreshold.HughesInput`](../../box-congruences-and-moments/lean/BeyondBox/MarkedThreshold/Offers.lean#L41) · [`MarkedComparison.Published`](../../box-congruences-and-moments/lean/BeyondBox/MarkedComparison/Bands.lean#L102) · [Research reference](https://arxiv.org/pdf/2612.15815v1)

<a id="step-bv"></a>

### Ch. 5 · Input · Maximal Bombieri–Vinogradov

**Research input** · Use the standard maximal estimate for primes in progressions with the level specialized to at most the cube root.

[Paper source](../paper/sections/marked-threshold.tex#L53) · [`MarkedThreshold.DistributionInput`](../../box-congruences-and-moments/lean/BeyondBox/MarkedThreshold/Offers.lean#L45) · [`MarkedComparison.MaximalBV`](../../box-congruences-and-moments/lean/BeyondBox/MarkedComparison/PrimePiece.lean#L79) · [Research reference](https://personal.science.psu.edu/rcv4/Bombieri.pdf)

<a id="step-prod-sieve"></a>

### Ch. 5 · Input · Mertens product estimate

**Research input** · Rosser and Schoenfeld, Theorems 7 and 8, give the product estimate for the uniform sieve budget.

[Paper source](../paper/sections/local-assembly.tex#L3) · [`TupleBudgets.ProductInput`](../../box-congruences-and-moments/lean/BeyondBox/TupleBudgets/Mertens.lean#L21) · [Research reference](https://doi.org/10.1215/ijm/1255631807)

<a id="step-liouville"></a>

### Ch. 5 · Input · Summatory Liouville cancellation

**Research input** · Use the case of exponent zero in Humphries, Theorem 2.1. This supplies any fixed logarithmic saving in the unweighted sum.

[Paper source](../paper/sections/local-assembly.tex#L3) · [`SiftTuples.HumphriesInput`](../../box-congruences-and-moments/lean/BeyondBox/SiftTuples/Growth.lean#L99) · [Research reference](https://arxiv.org/pdf/1108.1524#page=5)

<a id="step-tuples"></a>

### Ch. 5 · Sieve · Labelled factors and higher powers

**Conditional proof** · Control subbox suprema, subtract the prime powers and keep the local congruence factors in the singular series. The simultaneous sieve also charges reserve failures.

Uses [Prime estimate with variable start](#step-hughes) · [Maximal Bombieri–Vinogradov](#step-bv) · [Mertens product estimate](#step-prod-sieve) · [Summatory Liouville cancellation](#step-liouville)

[Paper source](../paper/sections/local-titchmarsh.tex#L157) · [`LocalTitchmarsh.Input.labelled_factors`](../../box-congruences-and-moments/lean/BeyondBox/LocalTitchmarsh/Labelled.lean#L67) · [`LocalTitchmarsh.balanced_asymptotic`](../../box-congruences-and-moments/lean/BeyondBox/LocalTitchmarsh/Balanced.lean#L58) · [`TupleBudgets.double_eventually`](../../box-congruences-and-moments/lean/BeyondBox/TupleBudgets/Double.lean#L26)

<a id="step-records"></a>

### Ch. 5 · Observation · Primary and reserve searches

**Conditional proof** · Choose a threshold before the box and partition. Sum errors over the recorded factors while preserving the event of reaching the reserve stage.

Uses [Labelled factors and higher powers](#step-tuples)

[Paper source](../paper/sections/marked-comparison.tex#L375) · [`MarkedThreshold.eventual_marked`](../../box-congruences-and-moments/lean/BeyondBox/MarkedThreshold/Main.lean#L26) · [`TupleBudgets.estimates_eventually`](../../box-congruences-and-moments/lean/BeyondBox/TupleBudgets/Estimates.lean#L37)

<a id="step-local"></a>

### Ch. 5 · Main · Uniform localized Titchmarsh law

**Conditional proof** · Choose a margin before the sizes are fixed. Assemble the losses over the full modulus block and every subbox. The same estimate controls the marked records and their joint law.

Uses [Labelled factors and higher powers](#step-tuples) · [Primary and reserve searches](#step-records) · [Mertens product estimate](#step-prod-sieve) · [Summatory Liouville cancellation](#step-liouville)

[Paper source](../paper/sections/local-assembly.tex#L138) · [`LocalAssembly.labelled_factors`](../../box-congruences-and-moments/lean/BeyondBox/LocalAssembly/Synthesis.lean#L94) · [`LocalAssembly.balanced`](../../box-congruences-and-moments/lean/BeyondBox/LocalAssembly/Balanced.lean#L45) · [`LocalAssembly.records`](../../box-congruences-and-moments/lean/BeyondBox/LocalAssembly/Synthesis.lean#L48) · [`LocalAssembly.joint_law`](../../box-congruences-and-moments/lean/BeyondBox/LocalAssembly/Synthesis.lean#L67)

<a id="step-random"></a>

### Ch. 5 · Fourier moments · Control nested digit constraints

**Lean proof** · Order the nested digit constraints and bound the loss by their rank. Integrating the remaining oscillatory variables gives moments for one frequency band.

[Paper source](../paper/sections/random-oscillation.tex#L173) · [`RandomOscillation.conditional_band_moment`](../../box-congruences-and-moments/lean/BeyondBox/RandomOscillation/Main.lean#L75) · [`RandomOscillation.eventually_model_Lp`](../../box-congruences-and-moments/lean/BeyondBox/RandomOscillation/Main.lean#L44)

<a id="step-density"></a>

### Ch. 5 · Main · Sharp density thresholds for random products

**Lean proof** · Sum the band estimates to obtain Hölder densities in all nonzero directions simultaneously. The interval criterion for full digit images addresses Question 1 of Peres, Simon and Solomyak. The tail argument includes the critical case.

Uses [Control nested digit constraints](#step-random)

[Paper source](../paper/sections/product-density.tex#L101) · [`ProductDensity.density`](../../box-congruences-and-moments/lean/BeyondBox/ProductDensity/Main.lean#L32) · [`ProductDensity.full_threshold`](../../box-congruences-and-moments/lean/BeyondBox/ProductDensity/Main.lean#L38) · [`ProductDensity.iid_threshold`](../../box-congruences-and-moments/lean/BeyondBox/ProductDensity/Main.lean#L46) · [`ProductDensity.binary_threshold`](../../box-congruences-and-moments/lean/BeyondBox/ProductDensity/Main.lean#L56) · [`ProductDensity.sums`](../../box-congruences-and-moments/lean/BeyondBox/ProductDensity/Main.lean#L79) · [Research reference](https://arxiv.org/pdf/math/0502200#page=20)

<a id="step-ford-primes"></a>

### Ch. 5 · Input · Transfer prime-factor counts

**Research input** · Ford’s estimate compares counts of small prime factors with a model of independent prime variables.

[Paper source](../paper/sections/divisor-poisson.tex#L54) · [`DivisorPoisson.Ford`](../../box-congruences-and-moments/lean/BeyondBox/DivisorPoisson/Inputs.lean#L53) · [Research reference](https://arxiv.org/pdf/2006.12650)

<a id="step-harper"></a>

### Ch. 5 · Input · Twisted prime sums

**Research input** · Harper’s prime sum estimate is used with zero real shift. The text specifies the ordinary and oscillatory specializations.

[Paper source](../paper/sections/divisor-poisson.tex#L55) · [`DivisorPoisson.Harper`](../../box-congruences-and-moments/lean/BeyondBox/DivisorPoisson/Inputs.lean#L38) · [Research reference](https://wrap.warwick.ac.uk/160749/7/WRAP-Almost-sure-large-fluctuations-random-multiplicative-functions-2021.pdf)

<a id="step-match"></a>

### Ch. 5 · Input · Couple the integer and the limiting process

**Research input** · Haddad and Koukoulopoulos give a coupling sufficient for the required matching in probability.

[Paper source](../paper/sections/divisor-profile.tex#L24) · [`DivisorProfile.HaddadKoukoulopoulos`](../../box-congruences-and-moments/lean/BeyondBox/DivisorProfile/HK.lean#L34) · [`DivisorProfile.HaddadKoukoulopoulos.matched`](../../box-congruences-and-moments/lean/BeyondBox/DivisorProfile/HK.lean#L59) · [Research reference](https://arxiv.org/abs/2406.09360)

<a id="step-profile"></a>

### Ch. 5 · Main · A uniform local law for divisors

**Conditional proof** · Sum the high-frequency estimates, smooth and bracket all translates, then pass to suprema or reduced divisor ratios. The exponent must lie strictly below the threshold.

Uses [Control nested digit constraints](#step-random) · [Transfer prime-factor counts](#step-ford-primes) · [Twisted prime sums](#step-harper) · [Couple the integer and the limiting process](#step-match)

[Paper source](../paper/sections/divisor-poisson.tex#L210) · [`DivisorPoisson.divisor_band_tail`](../../box-congruences-and-moments/lean/BeyondBox/DivisorPoisson/Tail.lean#L97) · [`DivisorProfile.c09_local_law`](../../box-congruences-and-moments/lean/BeyondBox/DivisorProfile/Main.lean#L65) · [`DivisorProfile.c09_delta`](../../box-congruences-and-moments/lean/BeyondBox/DivisorProfile/Main.lean#L79) · [`DivisorProfile.c09_ratios`](../../box-congruences-and-moments/lean/BeyondBox/DivisorProfile/Main.lean#L87)

<a id="step-ek"></a>

### Ch. 5 · Input · Gaussian law for distinct prime factors

**Research input** · Only the classical Erdős–Kac law for the number of distinct prime factors is needed in the critical-width obstruction.

[Paper source](../paper/sections/divisor-boundary.tex#L6) · [`DivisorBoundary.ErdosKac`](../../box-congruences-and-moments/lean/BeyondBox/DivisorBoundary/ErdosKac.lean#L58) · [Research reference](https://www.renyi.hu/~p_erdos/1940-12.pdf)

<a id="step-critical"></a>

### Ch. 5 · Boundary · The critical divisor window fails

**Conditional proof** · Control the repeated-prime correction to the logarithm of the divisor count. A single atom then exceeds any fixed normalized threshold with lower limiting probability at least one half, even with fixed powers of log log X.

Uses [Gaussian law for distinct prime factors](#step-ek)

[Paper source](../paper/sections/divisor-boundary.tex#L40) · [`DivisorBoundary.large_peak`](../../box-congruences-and-moments/lean/BeyondBox/DivisorBoundary/Main.lean#L54) · [`DivisorBoundary.fails_tightness`](../../box-congruences-and-moments/lean/BeyondBox/DivisorBoundary/Main.lean#L69) · [`DivisorBoundary.critical_fails_tightness`](../../box-congruences-and-moments/lean/BeyondBox/DivisorBoundary/Main.lean#L77)

<a id="step-littlewood"></a>

### Ch. 5 · Deterministic · Restricted-prime minima

**Lean proof** · Split the denominator into its supported and coprime parts. Use the forbidden intervals to treat finite type and sparse heights, keeping the worst-target and fixed-target quantifiers separate.

[Paper source](../paper/sections/uniform-littlewood.tex#L156) · [`UniformLittlewood.distinct_quantifiers`](../../box-congruences-and-moments/lean/BeyondBox/UniformLittlewood/Ordinary.lean#L156) · [`UniformLittlewood.deterministic`](../../box-congruences-and-moments/lean/BeyondBox/UniformLittlewood/Effective.lean#L109) · [`UniformLittlewood.sparseHeights`](../../box-congruences-and-moments/lean/BeyondBox/UniformLittlewood/Dimension.lean#L170) · [`UniformLittlewood.finite_supply`](../../box-congruences-and-moments/lean/BeyondBox/UniformLittlewood/Limitation.lean#L72)

<a id="step-winning"></a>

### Ch. 5 · Game · One prime and absolute winning

**Lean proof** · Group turns by scale. Center separation allows a full-radius deletion to protect every relevant bad interval.

[Paper source](../paper/sections/power-probability.tex#L69) · [`PowerProbability.single_liminf`](../../box-congruences-and-moments/lean/BeyondBox/PowerProbability/Winning.lean#L36) · [`PowerProbability.single_limsup`](../../box-congruences-and-moments/lean/BeyondBox/PowerProbability/Winning.lean#L48)

<a id="step-supported"></a>

### Ch. 5 · Metric · Exact exponent for supported products

**Lean proof** · Average over a grid by finite translations, control double hits by the reduced ratio, then iterate the probability of a miss. A matching geometric sum gives exponent 1−|S| almost everywhere.

Uses [Restricted-prime minima](#step-littlewood)

[Paper source](../paper/sections/power-probability.tex#L147) · [`PowerProbability.prime_power_probability`](../../box-congruences-and-moments/lean/BeyondBox/PowerProbability/Finite.lean#L31) · [`PowerProbability.exact_supported_exponent`](../../box-congruences-and-moments/lean/BeyondBox/PowerProbability/Main.lean#L25)

<a id="step-twoprime"></a>

### Ch. 5 · Open · The homogeneous two-prime question

**Open scope** · The statements about typical coefficients, finite type and individual primes leave the proposed homogeneous law for every coefficient with primes 2 and 3 open.

Uses [Exact exponent for supported products](#step-supported) · [One prime and absolute winning](#step-winning)

[Paper source](../paper/BeyondBoxCongruences.tex#L1724)


<a id="chapter-6"></a>

## 6. Radicals and distinct fields

[Jump to the chapter list](#find-a-proof)

<a id="step-radmodel"></a>

### Ch. 6 · Models · Fixed pairs and local metrics

**Data to supply** · Supply the global pairs, divisors and compatible local height comparisons for the radical inequality. Their construction is external.

Uses [Truncated height inequality](#step-height)

[Paper source](../paper/sections/radical-bound.tex#L1) · [`RadicalBound.Presented`](../../box-congruences-and-moments/lean/BeyondBox/RadicalBound/Blowup.lean#L114) · [`RadicalBound.BinaryPresentation`](../../box-congruences-and-moments/lean/BeyondBox/RadicalBound/Application.lean#L46) · [`RadicalBound.IntegralPresentation`](../../box-congruences-and-moments/lean/BeyondBox/RadicalBound/Application.lean#L43)

<a id="step-rad"></a>

### Ch. 6 · Truncation · Small radicals

**Conditional proof** · Use both truncations, preserving the sign of the value and the distinction between one integral coordinate and a primitive rational pair.

Uses [Fixed pairs and local metrics](#step-radmodel)

[Paper source](../paper/sections/radical-bound.tex#L232) · [`RadicalBound.integral_of_fixed`](../../box-congruences-and-moments/lean/BeyondBox/RadicalBound/Application.lean#L76) · [`RadicalBound.rational_of_fixed`](../../box-congruences-and-moments/lean/BeyondBox/RadicalBound/Application.lean#L83)

<a id="step-bw"></a>

### Ch. 6 · Input · Translated lattice counts

**Research input** · Barroero and Widmer, Theorem 1.3, supplies single-translate estimates in fixed definable families. The summation over the translates is formalized.

[Paper source](../paper/sections/granville-twists.tex#L210) · [`GranvilleCount.LineBW`](../../box-congruences-and-moments/lean/BeyondBox/GranvilleCount/Lattice.lean#L24) · [`GranvilleCount.PlaneBW`](../../box-congruences-and-moments/lean/BeyondBox/GranvilleCount/Lattice.lean#L29) · [`FieldParameters.Volume.BarroeroWidmer`](../../box-congruences-and-moments/lean/BeyondBox/FieldParameters/Barroero.lean#L33) · [`RankAssembly.Translates`](../../box-congruences-and-moments/lean/BeyondBox/RankAssembly/Main.lean#L22) · [Research reference](https://arxiv.org/pdf/1210.5943)

<a id="step-gran"></a>

### Ch. 6 · Arguments · Granville parameter counts

**Conditional proof** · Split the square part, truncate the costly remainder and sum the lattice errors. Local divisibility probabilities yield the product constant.

Uses [Small radicals](#step-rad) · [Translated lattice counts](#step-bw)

[Paper source](../paper/sections/granville-count.tex#L212) · [`GranvilleCount.lineFull`](../../box-congruences-and-moments/lean/BeyondBox/GranvilleCount/Inputs.lean#L46) · [`GranvilleCount.planeSplit`](../../box-congruences-and-moments/lean/BeyondBox/GranvilleCount/Inputs.lean#L60) · [`GranvilleCount.series_product`](../../box-congruences-and-moments/lean/BeyondBox/GranvilleCount/Inputs.lean#L25)

<a id="step-twists"></a>

### Ch. 6 · Main · Distinct signed twists

**Conditional proof** · Separate symmetry graphs from exceptional collisions before dividing by the group order. The passage to distinct twists uses the stated geometric and plane-counting inputs.

Uses [Granville parameter counts](#step-gran)

[Paper source](../paper/sections/granville-twists.tex#L211) · [`GranvilleTwists.granville_integral`](../../box-congruences-and-moments/lean/BeyondBox/GranvilleTwists/Synthesis.lean#L39) · [`GranvilleTwists.granville_rational`](../../box-congruences-and-moments/lean/BeyondBox/GranvilleTwists/Synthesis.lean#L56) · [`GranvilleTwists.rational_collision`](../../box-congruences-and-moments/lean/BeyondBox/GranvilleTwists/CoverCurves.lean#L93)

<a id="step-pointsmodel"></a>

### Ch. 6 · Models · Quotient and support families

**Data to supply** · Supply quotient charts, local different formulas, orbit identifications, fixed heights and moving families. They are not derived from an arbitrary curve in Lean.

Uses [Truncated height inequality](#step-height)

[Paper source](../paper/sections/new-points.tex#L31) · [`NewDiscriminant.Input`](../../box-congruences-and-moments/lean/BeyondBox/NewDiscriminant/Choice.lean#L28) · [`NewPoints.CurveGeometry`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Geometry.lean#L50) · [`NewPoints.Realization`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Main.lean#L46)

<a id="step-different"></a>

### Ch. 6 · Local · Bound the discriminant height

**Conditional proof** · Pass from orderings to residue orbits, sum local contributions and choose independent coordinates simultaneously across sites.

Uses [Quotient and support families](#step-pointsmodel)

[Paper source](../paper/sections/new-discriminant.tex#L236) · [`NewDiscriminant.OrderingQuotient.injection`](../../box-congruences-and-moments/lean/BeyondBox/NewDiscriminant/Descent.lean#L160) · [`NewDiscriminant.OrderingQuotient.height`](../../box-congruences-and-moments/lean/BeyondBox/NewDiscriminant/Main.lean#L148) · [`NewDiscriminant.Product.bound`](../../box-congruences-and-moments/lean/BeyondBox/NewDiscriminant/Product.lean#L191)

<a id="step-barthe"></a>

### Ch. 6 · Input · Radial isotropic position

**Research input** · Barthe’s rank criterion supplies a real change of coordinates. Apply the rational hyperplane consequence to select a spanning sample. See Artstein-Avidan, Kaplan and Sharir, §2.

[Paper source](../paper/sections/moving-supports.tex#L194) · [`MovingSupports.UniformBarthe`](../../box-congruences-and-moments/lean/BeyondBox/MovingSupports/Isotropy.lean#L25) · [`MovingSupports.UniformBarthe.specialize`](../../box-congruences-and-moments/lean/BeyondBox/MovingSupports/Isotropy.lean#L95) · [Research reference](https://arxiv.org/abs/2005.04918)

<a id="step-new"></a>

### Ch. 6 · Main · New points of fixed degree

**Conditional proof** · Choose a transverse evaluation and a basis of sites on the moving support. Apply the height bound with the support fixed first. The pencil comparison adds degree and coordinate data.

Uses [Bound the discriminant height](#step-different) · [Radial isotropic position](#step-barthe)

[Paper source](../paper/sections/moving-supports.tex#L223) · [`MovingSupports.MovingChart.span_selection`](../../box-congruences-and-moments/lean/BeyondBox/MovingSupports/Literal.lean#L48) · [`NewPoints.uniform_points`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Main.lean#L62) · [`NewPoints.uniform_pencil`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Main.lean#L73)

<a id="step-projective"></a>

### Ch. 6 · Input · Projective counting estimate

**Research input** · Barreto and Price, version 1, Lemma 2.2, Theorem 3.1 and Corollary 1.4. This preprint input concerns the refined projective count after slicing. The preceding spanning argument uses a separate rank criterion.

[Paper source](../paper/BeyondBoxCongruences.tex#L1944) · [`NewPoints.Projective.Estimate`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Abel.lean#L36) · [Research reference](https://hexagonmath.org/pdf/2612.02325v1)

<a id="step-abel"></a>

### Ch. 6 · Refinement · Abel slices and field density

**Conditional proof** · Pass to bounded-degree Abel slices. The projective estimate is required for this refinement. Comparing with a family of fields also requires a lower bound with a strictly larger exponent.

Uses [New points of fixed degree](#step-new) · [Projective counting estimate](#step-projective)

[Paper source](../paper/sections/new-points.tex#L236) · [`NewPoints.uniform_abel`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Main.lean#L85) · [`NewPoints.degree_density`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Closed.lean#L124) · [`NewPoints.quadratic_density`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Closed.lean#L136) · [`NewPoints.fields_rare`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Density.lean#L93)

<a id="step-cover-model"></a>

### Ch. 6 · Models · Arithmetic and geometric data for covers

**Data to supply** · Specify the branch and chart data for a fixed cover. Identify the connected fibre labels with distinct field classes of the indicated discriminants. The comparison of coincident fibres needs the symmetry graphs of this same cover.

Uses [Truncated height inequality](#step-height)

[Paper source](../paper/BeyondBoxCongruences.tex#L2041) · [`BranchFactors.Cover`](../../box-congruences-and-moments/lean/BeyondBox/BranchFactors/Cover.lean#L22) · [`BranchFactors.Models`](../../box-congruences-and-moments/lean/BeyondBox/BranchFactors/Cutoff.lean#L24) · [`FieldParameters.Charts`](../../box-congruences-and-moments/lean/BeyondBox/FieldParameters/Formula.lean#L29) · [`SpecializationFields.Counted`](../../box-congruences-and-moments/lean/BeyondBox/SpecializationFields/Counted.lean#L23) · [`SpecializationFields.FibreAlgebra.GraphData`](../../box-congruences-and-moments/lean/BeyondBox/SpecializationFields/Schemes.lean#L37) · [`SpecializationFields.Realization`](../../box-congruences-and-moments/lean/BeyondBox/SpecializationFields/Realization.lean#L25)

<a id="step-branch"></a>

### Ch. 6 · Local · Tame losses and repeated branches

**Conditional proof** · The branch factors give local densities and the product is positive. The proof keeps the analytic charts, tame specialization information and bad-prime bounds explicit.

Uses [Fixed pairs and local metrics](#step-radmodel) · [Arithmetic and geometric data for covers](#step-cover-model)

[Paper source](../paper/sections/branch-factors.tex#L177) · [`BranchFactors.BranchData.positive_constant`](../../box-congruences-and-moments/lean/BeyondBox/BranchFactors/Forms.lean#L67) · [`BranchFactors.LocalForm.integral_eq`](../../box-congruences-and-moments/lean/BeyondBox/BranchFactors/Realization.lean#L39) · [`BranchFactors.radical_tail`](../../box-congruences-and-moments/lean/BeyondBox/BranchFactors/Cutoff.lean#L28)

<a id="step-params"></a>

### Ch. 6 · Parameters · Count connected specializations

**Conditional proof** · Sum the local weights over real cusps and rational lattices. Serre’s fixed-cover estimate controls parameters with a proper orbit. Actual cover models are additional input.

Uses [Tame losses and repeated branches](#step-branch) · [Translated lattice counts](#step-bw)

[Paper source](../paper/sections/field-parameters.tex#L21) · [`FieldParameters.Canonical.branch_parameters`](../../box-congruences-and-moments/lean/BeyondBox/FieldParameters/IntegralReal.lean#L29)

<a id="step-fields"></a>

### Ch. 6 · Main · Distinct unmarked fields

**Conditional proof** · Remove pairs off the symmetry graphs. Once the action is free on the retained fibres, division by the number of base transformations gives distinct fields. A density claim also requires a lower bound counting all fields.

Uses [Count connected specializations](#step-params) · [Arithmetic and geometric data for covers](#step-cover-model)

[Paper source](../paper/sections/specialization-fields.tex#L51) · [`SpecializationFields.specialization_theorem`](../../box-congruences-and-moments/lean/BeyondBox/SpecializationFields/Main.lean#L50) · [`SpecializationFields.FibreAlgebra.unmarked_fields`](../../box-congruences-and-moments/lean/BeyondBox/SpecializationFields/Unmarked.lean#L68) · [`SpecializationFields.simultaneous`](../../box-congruences-and-moments/lean/BeyondBox/SpecializationFields/Simultaneous.lean#L37) · [Research reference](https://arxiv.org/pdf/1904.05051)

<a id="step-s3"></a>

### Ch. 6 · Example · A symmetric cover of degree six

**Conditional proof** · The generic group calculation is algebraic. The count keeps local and height inputs. Two interval enclosures checked outside Lean enter the numerical radius alongside the proved logarithmic tail.

Uses [Distinct unmarked fields](#step-fields)

[Paper source](../paper/sections/new-points.tex#L314) · [`NewPoints.Sextic.symmetric_cover`](../../box-congruences-and-moments/lean/BeyondBox/NewPoints/Galois.lean#L99) · [`SymmetricCover.sextic_specializations`](../../box-congruences-and-moments/lean/BeyondBox/SymmetricCover/Endpoint.lean#L38) · [`SymmetricCover.cStar_radius`](../../box-congruences-and-moments/lean/BeyondBox/SymmetricCover/Main.lean#L26)

<a id="step-icosa"></a>

### Ch. 6 · Polynomial · The geometric alternating group

**Lean proof** · A simple pole and a degree drop force a large orbit. Use the discriminant and the orbit size to determine the group and the character of the twist.

[Paper source](../paper/sections/icosahedron.tex#L141) · [`Icosahedron.geometric_group`](../../box-congruences-and-moments/lean/BeyondBox/Icosahedron/Geometric.lean#L24) · [`Icosahedron.twist_character`](../../box-congruences-and-moments/lean/BeyondBox/Icosahedron/TwistCharacter.lean#L75) · [`Icosahedron.discr_f`](../../box-congruences-and-moments/lean/BeyondBox/Icosahedron/Discriminants.lean#L68)

<a id="step-diagonal-model"></a>

### Ch. 6 · Models · Twists of the quintic family

**Data to supply** · Realize the resolutions for the screened parameters and the twists of the family. Specify the splitting data for irreducible specializations. The estimate for the number of successful parameters is then a conclusion.

Uses [Truncated height inequality](#step-height)

[Paper source](../paper/sections/weighted-diagonal.tex#L268) · [`WeightedDiagonal.Rational.GeometricData`](../../box-congruences-and-moments/lean/BeyondBox/WeightedDiagonal/Concrete.lean#L82)

<a id="step-weighted"></a>

### Ch. 6 · Supply · Weighted diagonals and the squarefree supply

**Conditional proof** · Apply the weighted diagonal comparison with the explicit rational sieve. The geometric model, specialization and height data still need realizations.

Uses [The geometric alternating group](#step-icosa) · [Twists of the quintic family](#step-diagonal-model)

[Paper source](../paper/sections/weighted-diagonal.tex#L309) · [`WeightedDiagonal.icosahedral_of_geometric_data`](../../box-congruences-and-moments/lean/BeyondBox/WeightedDiagonal/Main.lean#L113)

<a id="step-lifting-model"></a>

### Ch. 6 · Models · Ramification for the lifted quotient

**Data to supply** · Use a continuous quotient over the prescribed map with compatible ramification at the good and bad places. The twisted parameter boxes have to be supplied for every orbit.

[Paper source](../paper/sections/quotient-lift.tex#L54) · [`QuotientLift.Realization`](../../box-congruences-and-moments/lean/BeyondBox/QuotientLift/Discriminant.lean#L28) · [`QuotientLift.Problem`](../../box-congruences-and-moments/lean/BeyondBox/QuotientLift/Problem.lean#L23) · [`QuotientLift.Ramification`](../../box-congruences-and-moments/lean/BeyondBox/QuotientLift/Ramification.lean#L26) · [`QuotientLift.Places`](../../box-congruences-and-moments/lean/BeyondBox/QuotientLift/IdealData.lean#L55) · [`QuotientLift.Problem.TwistedBox`](../../box-congruences-and-moments/lean/BeyondBox/QuotientLift/TwistedBox.lean#L30)

<a id="step-sign"></a>

### Ch. 6 · Lifting · Prescribed quadratic quotient

**Conditional proof** · Twist to the prescribed sign over each stabilizer field. The unmarked count requires the stipulated local and height data for the weighted family.

Uses [The geometric alternating group](#step-icosa) · [Weighted diagonals and the squarefree supply](#step-weighted) · [Ramification for the lifted quotient](#step-lifting-model)

[Paper source](../paper/sections/quotient-lift.tex#L176) · [`QuotientLift.prescribed_sign`](../../box-congruences-and-moments/lean/BeyondBox/QuotientLift/Main.lean#L25)

<a id="step-products"></a>

### Ch. 6 · Products · Direct and wreath products

**Conditional proof** · For direct products compare the normalized genera and count independent specializations. The wreath estimate uses separate lattice, group and ramification data and does not assume (V).

Uses [Distinct unmarked fields](#step-fields)

[Paper source](../paper/sections/field-products.tex#L137) · [`FieldProducts.direct_density`](../../box-congruences-and-moments/lean/BeyondBox/FieldProducts/Product.lean#L123) · [`FieldProducts.wreath_lower`](../../box-congruences-and-moments/lean/BeyondBox/FieldProducts/Symmetric.lean#L168)

<a id="step-quintic"></a>

### Ch. 6 · Example · An explicit quintic order

**Lean proof** · Use an integral basis and local maximality tests to compute the field discriminant and the power-basis index 847. The square dividing that index affects the field count.

[Paper source](../paper/sections/square-algebra.tex#L160) · [`SquareAlgebra.Example.explicit_basis`](../../box-congruences-and-moments/lean/BeyondBox/SquareAlgebra/Field.lean#L48) · [`SquareAlgebra.Example.field_discriminant`](../../box-congruences-and-moments/lean/BeyondBox/SquareAlgebra/Field.lean#L52) · [`SquareAlgebra.Example.power_index`](../../box-congruences-and-moments/lean/BeyondBox/SquareAlgebra/Index.lean#L66)

<a id="step-cubic-bg"></a>

### Ch. 6 · Input · Curve and projection results

**Data to supply** · The general inputs cover finite étale orbits, completion of curves, Riemann–Hurwitz, Hasse–Weil, the differential criterion for dominance, projections of bounded degree and plane Bézout. The arithmetic families are then constructed in Lean.

[Paper source](../paper/sections/cubic-rows.tex#L1) · [`CubicRows.Standard`](../../box-congruences-and-moments/lean/BeyondBox/CubicRows/Standard.lean#L89) · [`CubicSurface.Standard`](../../box-congruences-and-moments/lean/BeyondBox/CubicSurface/Standard.lean#L81)

<a id="step-cubic-model"></a>

### Ch. 6 · Geometry · The translated cubics

**Conditional proof** · Control the row sums by completing finite covers. Use the differential on a smooth sheet and primitive projection relations to bound exceptional gradients. This supplies both model estimates used in the finite sum.

Uses [Curve and projection results](#step-cubic-bg)

[Paper source](../paper/sections/cubic-surface.tex#L1) · [`CubicRows.rows`](../../box-congruences-and-moments/lean/BeyondBox/CubicRows/Main.lean#L21) · [`CubicHessian.tangent_sheet`](../../box-congruences-and-moments/lean/BeyondBox/CubicHessian/Dual.lean#L104) · [`CubicHessian.exists_regular_sheet`](../../box-congruences-and-moments/lean/BeyondBox/CubicHessian/Main.lean#L56) · [`CubicSurface.surface_models`](../../box-congruences-and-moments/lean/BeyondBox/CubicSurface/Surface.lean#L24) · [`CubicSurface.geometry`](../../box-congruences-and-moments/lean/BeyondBox/CubicSurface/Surface.lean#L54)

<a id="step-cubic"></a>

### Ch. 6 · Fourier · Weights for a prescribed square

**Conditional proof** · Use triangular weights and finite Fourier inversion on the vertical classes. A second-difference bound controls the coefficients. The translated cubic models provide the row and gradient estimates.

Uses [The translated cubics](#step-cubic-model)

[Paper source](../paper/sections/cubic-weights.tex#L32) · [`CubicWeights.boxes`](../../box-congruences-and-moments/lean/BeyondBox/CubicWeights/Main.lean#L21) · [`SquareAssembly.Spectrum.line`](../../box-congruences-and-moments/lean/BeyondBox/SquareAssembly/Spectrum.lean#L57) · [`CubicFourier.Grid.hard_bound`](../../box-congruences-and-moments/lean/BeyondBox/CubicFourier/Grid.lean#L90)

<a id="step-tail"></a>

### Ch. 6 · Height estimates · Large squares and repetitions

**Conditional proof** · Truncate repeated prime factors on the restricted lattice. The sparse estimate and the repetition bound retain explicit fixed pairs, resolution data and height comparisons.

Uses [Truncated height inequality](#step-height)

[Paper source](../paper/sections/square-algebra.tex#L125) · [`SquareAlgebra.uniform_repetitions`](../../box-congruences-and-moments/lean/BeyondBox/SquareAlgebra/Multiplicity.lean#L23) · [`SquareTail.large_explicit`](../../box-congruences-and-moments/lean/BeyondBox/SquareTail/Main.lean#L116)

<a id="step-power"></a>

### Ch. 6 · Main · Improved field lower bounds

**Conditional proof** · Combine the prescribed-square count with the large-prime and repetition estimates. Under the height, local-field, geometric and prime inputs, the exponents are 11/564, 55/188 and 55/94 for the three families specified by the theorem.

Uses [Weights for a prescribed square](#step-cubic) · [Large squares and repetitions](#step-tail)

[Paper source](../paper/BeyondBoxCongruences.tex#L2335) · [`CubicSurface.estimate`](../../box-congruences-and-moments/lean/BeyondBox/CubicSurface/Main.lean#L24) · [`CubicSurface.distinct_parameters`](../../box-congruences-and-moments/lean/BeyondBox/CubicSurface/Main.lean#L30) · [`CubicSurface.bounds`](../../box-congruences-and-moments/lean/BeyondBox/CubicSurface/Main.lean#L37) · [`CubicSurface.period_bound`](../../box-congruences-and-moments/lean/BeyondBox/CubicSurface/Main.lean#L46)

<a id="step-many-fields"></a>

### Ch. 6 · Consequence · Many unramified extensions

**Conditional proof** · Feed the proved parameter supply into the compositum argument with compatible inertia choices. For either sign and fixed 0 < c < 55/94 the exponent can be any r < 55/94 − c. Each base supports at least c log X / log log X independent unramified A₅-extensions.

Uses [Improved field lower bounds](#step-power)

[Paper source](../paper/sections/field-products.tex#L320) · [`FieldProducts.LocalTheory.independent_combined`](../../box-congruences-and-moments/lean/BeyondBox/FieldProducts/Combined.lean#L81) · [`FieldConsequences.many_extensions`](../../box-congruences-and-moments/lean/BeyondBox/FieldConsequences/Main.lean#L24)


<a id="chapter-7"></a>

## 7. Quadratic twists

[Jump to the chapter list](#find-a-proof)

<a id="step-kummer"></a>

### Ch. 7 · Height · Kummer surface and fixed supports

**Conditional proof** · Combine the proved height floor with a comparison on the exceptional supports. The fixed geometric, Jacobian and lattice data remain hypotheses.

Uses [Truncated height inequality](#step-height)

[Paper source](../paper/sections/twist-kummer.tex#L230) · [`TwistKummer.fixed_twists`](../../box-congruences-and-moments/lean/BeyondBox/TwistKummer/Main.lean#L64) · [`TwistKummer.fixed_pairs`](../../box-congruences-and-moments/lean/BeyondBox/TwistKummer/Main.lean#L71)

<a id="step-rank-model"></a>

### Ch. 7 · Models · Parameter charts for independent points

**Data to supply** · Supply a compatible geometric atlas, height transport, specialization and comparisons on pairs. The primitive binary chart must carry homogeneous point coordinates or the local duplication and polar integration data for binding maps.

[Paper source](../paper/sections/twist-kummer.tex#L232) · [`TwistKummer.Inputs`](../../box-congruences-and-moments/lean/BeyondBox/TwistKummer/Concrete.lean#L31) · [`RankAssembly.Inputs`](../../box-congruences-and-moments/lean/BeyondBox/RankAssembly/Main.lean#L55) · [`RankAssembly.Packet.LocalInputs`](../../box-congruences-and-moments/lean/BeyondBox/RankAssembly/Main.lean#L35)

<a id="step-strata"></a>

### Ch. 7 · Densities · Distribution of exact square parts

**Conditional proof** · Recover the square-part distribution by grouping an absolutely convergent sum over multiples. The measure calculation controls both support and decay on the restricted primitive domain.

Uses [Small radicals](#step-rad) · [Translated lattice counts](#step-bw)

[Paper source](../paper/sections/rank-strata.tex#L1) · [`RankStrata.make`](../../box-congruences-and-moments/lean/BeyondBox/RankStrata/Discrete.lean#L57) · [`RankStrata.multiples`](../../box-congruences-and-moments/lean/BeyondBox/RankStrata/Inversion.lean#L70) · [`RankStrata.Profile.sum_restrict`](../../box-congruences-and-moments/lean/BeyondBox/RankStrata/Measure.lean#L66) · [`RankStrata.Profile.massData`](../../box-congruences-and-moments/lean/BeyondBox/RankStrata/Main.lean#L41)

<a id="step-parameters"></a>

### Ch. 7 · Vectors · Primitive parameter asymptotic

**Conditional proof** · In the slack case use the homogeneous height upper bound. Otherwise sandwich the local height tests by sampled grids and sum the exact strata. This also covers βn = 2. The vector count precedes identification of twists.

Uses [Small radicals](#step-rad) · [Translated lattice counts](#step-bw) · [Parameter charts for independent points](#step-rank-model) · [Distribution of exact square parts](#step-strata)

[Paper source](../paper/sections/rank-slack.tex#L84) · [`RankSlack.slack`](../../box-congruences-and-moments/lean/BeyondBox/RankSlack/Main.lean#L33) · [`RankGrid.grids`](../../box-congruences-and-moments/lean/BeyondBox/RankGrid/Main.lean#L30) · [`RankAssembly.Packet.window`](../../box-congruences-and-moments/lean/BeyondBox/RankAssembly/Main.lean#L40) · [`TwistParameters.ParameterData.asymptotic`](../../box-congruences-and-moments/lean/BeyondBox/TwistParameters/Law.lean#L35) · [`TwistParameters.ParameterData.law`](../../box-congruences-and-moments/lean/BeyondBox/TwistParameters/Law.lean#L75)

<a id="step-rank"></a>

### Ch. 7 · Several points · Distinct twists with independent points

**Conditional proof** · Reduce to independent odd maps and unite the tests over the projective stabilizer before dividing. Bounds on coincidences yield a leading term with a power saving for positive exponent and a subpower estimate at exponent zero.

Uses [Kummer surface and fixed supports](#step-kummer) · [Parameter charts for independent points](#step-rank-model) · [Primitive parameter asymptotic](#step-parameters)

[Paper source](../paper/sections/rank-assembly.tex#L59) · [`RankAssembly.Inputs.all_ranks`](../../box-congruences-and-moments/lean/BeyondBox/RankAssembly/Main.lean#L90) · [`RankAssembly.Inputs.fixed`](../../box-congruences-and-moments/lean/BeyondBox/RankAssembly/Main.lean#L74) · [`TwistRank.FixedInputs.all_ranks`](../../box-congruences-and-moments/lean/BeyondBox/TwistRank/Fixed.lean#L79)

<a id="step-volume"></a>

### Ch. 7 · Normalization · The unrestricted real domain has infinite volume

**Lean proof** · A scaled positive-area slice contributes an integral of du/u at the origin. This gives a separate diagnostic. The discrete conclusion uses the direct lower bound.

[Paper source](../paper/sections/twist-asymptotic.tex#L24) · [`TwistAsymptotic.proposed_volume_infinite`](../../box-congruences-and-moments/lean/BeyondBox/TwistAsymptotic/Volume.lean#L65)

<a id="step-quartic"></a>

### Ch. 7 · Input · Uniform point bound off lines

**Research input** · Use Salberger’s Theorem 0.5 on the complement of lines. This estimate enters both the direct logarithm test and the short-range multiplicity control.

[Paper source](../paper/sections/twist-frames.tex#L18) · [`TwistAsymptotic.UniformSurfaceBound`](../../box-congruences-and-moments/lean/BeyondBox/TwistAsymptotic/Salberger.lean#L61) · [`TwistLogTest.SalbergerQuartic`](../../box-congruences-and-moments/lean/BeyondBox/TwistLogTest/Determinant.lean#L53) · [Research reference](https://doi.org/10.1112/plms.12508)

<a id="step-log"></a>

### Ch. 7 · Test · Four logarithms in the split example

**Conditional proof** · A rectangular congruence sieve yields four independent harmonic sums. At α = 1/240, the lower bound conflicts with the cubic-logarithm equivalent for the specified positive-height count in Petit, arXiv v3. The comparison is version-specific.

Uses [Uniform point bound off lines](#step-quartic)

[Paper source](../paper/sections/twist-log-test.tex#L14) · [`TwistLogTest.corrected_lower`](../../box-congruences-and-moments/lean/BeyondBox/TwistLogTest/Main.lean#L25) · [`TwistLogTest.split_counterexample`](../../box-congruences-and-moments/lean/BeyondBox/TwistLogTest/Main.lean#L56) · [`TwistLogTest.no_cubic_asymptotic`](../../box-congruences-and-moments/lean/BeyondBox/TwistLogTest/Main.lean#L38) · [Research reference](https://arxiv.org/pdf/2004.02500v3)

<a id="step-dedekind"></a>

### Ch. 7 · Number fields · Local roots and Euler products

**Data to supply** · For each irreducible factor, provide the degree-one prime identification at good primes and the Dedekind zeta Euler product. The positive residue follows in Mathlib.

[Paper source](../paper/sections/twist-euler.tex#L80) · [`TwistEuler.Dedekind`](../../box-congruences-and-moments/lean/BeyondBox/TwistEuler/Dedekind.lean#L29)

<a id="step-directions"></a>

### Ch. 7 · Directions · From quartic points to directional weights

**Conditional proof** · Construct the profile labels for primitive pairs and their local roots. Sum the planar discrepancies, evaluate the Euler factors and take the limit of the directional profile.

Uses [Local roots and Euler products](#step-dedekind)

[Paper source](../paper/sections/twist-census.tex#L8) · [`TwistCensus.physical`](../../box-congruences-and-moments/lean/BeyondBox/TwistCensus/Main.lean#L72) · [`TwistEuler.profiles`](../../box-congruences-and-moments/lean/BeyondBox/TwistEuler/Main.lean#L68) · [`TwistPlanar.planar`](../../box-congruences-and-moments/lean/BeyondBox/TwistPlanar/Main.lean#L68) · [`TwistFrames.actual_directional`](../../box-congruences-and-moments/lean/BeyondBox/TwistFrames/Main.lean#L58)

<a id="step-short-point"></a>

### Ch. 7 · Main · One-point count through 1/88

**Conditional proof** · Control extra directions on each positive squarefree twist using the quartic surface estimate. The leading constant is positive, with one extra logarithm from the denominator. Monotonicity gives divergence on the cubic scale for every positive exponent.

Uses [From quartic points to directional weights](#step-directions) · [Uniform point bound off lines](#step-quartic)

[Paper source](../paper/sections/twist-frames.tex#L104) · [`TwistFrames.actual_short_one_point`](../../box-congruences-and-moments/lean/BeyondBox/TwistFrames/Main.lean#L64) · [`TwistFrames.shortConstant_pos`](../../box-congruences-and-moments/lean/BeyondBox/TwistFrames/Main.lean#L55) · [`TwistFrames.actual_cubic_scale_divergence`](../../box-congruences-and-moments/lean/BeyondBox/TwistFrames/Main.lean#L70)

<a id="step-point-geom"></a>

### Ch. 7 · Geometry · Geometry and groups for pairs

**Data to supply** · Supply the binary presentations, Kummer geometry and free coordinates with the quadratic multiplication law for each positive squarefree twist. There is no hypothesis on the number of independent pairs.

[Paper source](../paper/sections/twist-long.tex#L1) · [`TwistLong.Presentation`](../../box-congruences-and-moments/lean/BeyondBox/TwistLong/Presentation.lean#L41) · [`TwistCrossing.PairGeometry`](../../box-congruences-and-moments/lean/BeyondBox/TwistCrossing/Projection.lean#L74)

<a id="step-pair-error"></a>

### Ch. 7 · Collisions · Charge independent pairs

**Conditional proof** · Split at parameter height X¹⁄⁵ and apply the radical bound above that cutoff. The resulting error O(X²⁄⁵) suffices both for the equivalent and for the gain.

Uses [Geometry and groups for pairs](#step-point-geom) · [Kummer surface and fixed supports](#step-kummer) · [Small radicals](#step-rad)

[Paper source](../paper/sections/twist-crossing.tex#L1) · [`TwistCrossing.PairGeometry.estimate`](../../box-congruences-and-moments/lean/BeyondBox/TwistCrossing/Projection.lean#L79) · [`TwistCrossing.PairGeometry.error`](../../box-congruences-and-moments/lean/BeyondBox/TwistCrossing/Error.lean#L80)

<a id="step-minimum"></a>

### Ch. 7 · Sieve · The shortest vector and the radical tail

**Conditional proof** · Track the first minimum in each primitive lattice. Bound lifts using the square part of the nonzero quartic value at the shortest vector. The separate upper bound holds at every fixed positive cutoff.

Uses [Small radicals](#step-rad)

[Paper source](../paper/sections/twist-minimum.tex#L1) · [`TwistLong.box`](../../box-congruences-and-moments/lean/BeyondBox/TwistLong/Box.lean#L47) · [`TwistLong.minima`](../../box-congruences-and-moments/lean/BeyondBox/TwistLong/Main.lean#L47) · [`TwistMinimum.planar`](../../box-congruences-and-moments/lean/BeyondBox/TwistMinimum/Main.lean#L63) · [`TwistExtended.long_data`](../../box-congruences-and-moments/lean/BeyondBox/TwistExtended/Discard.lean#L26) · [`TwistExtended.actual_upper`](../../box-congruences-and-moments/lean/BeyondBox/TwistExtended/Upper.lean#L64)

<a id="step-long-point"></a>

### Ch. 7 · Extended range · One point through 1/8

**Conditional proof** · Apply the extended directional sieve and subtract the charged pairs. The same positive coefficient as in the shorter range applies up to and including 1/8.

Uses [From quartic points to directional weights](#step-directions) · [The shortest vector and the radical tail](#step-minimum) · [Charge independent pairs](#step-pair-error)

[Paper source](../paper/sections/twist-crossing.tex#L1) · [`TwistExtended.extended_directional`](../../box-congruences-and-moments/lean/BeyondBox/TwistExtended/Main.lean#L38) · [`TwistCrossing.extended_one_point`](../../box-congruences-and-moments/lean/BeyondBox/TwistCrossing/Transfer.lean#L54)

<a id="step-frob"></a>

### Ch. 7 · Input · A scalar Frobenian mean

**Research input** · Apply Loughran and Matthiesen, Lemma 2.8, to each squarefree local weight. Fix the finite exclusions before taking the mean. No uniformity in the exclusions is used.

[Paper source](../paper/sections/cross-moduli.tex#L1) · [`CrossModuli.FrobenianMean`](../../box-congruences-and-moments/lean/BeyondBox/CrossModuli/Base.lean#L35) · [`CrossModuli.MeanData`](../../box-congruences-and-moments/lean/BeyondBox/CrossModuli/Labels.lean#L44) · [Research reference](https://doi.org/10.4171/JEMS/1374)

<a id="step-erdos-turan"></a>

### Ch. 7 · Input · Erdős–Turán discrepancy

**Research input** · Use the one-dimensional discrepancy estimate for intervals starting at zero. The harmonic frequency weights are retained in the sum.

[Paper source](../paper/sections/cross-distribution.tex#L1) · [`CrossDistribution.ErdosTuran`](../../box-congruences-and-moments/lean/BeyondBox/CrossDistribution/Basic.lean#L27) · [Research reference](https://www.oemg.ac.at/IMN/imn220.pdf)

<a id="step-weyl"></a>

### Ch. 7 · Input · Quadratic Weyl bound

**Research input** · Use Vaughan, Lemma 2.4, in degree two on consecutive integers for a reduced rational approximation to the leading coefficient.

[Paper source](../paper/sections/cross-distribution.tex#L1) · [`CrossDistribution.Weyl`](../../box-congruences-and-moments/lean/BeyondBox/CrossDistribution/Basic.lean#L35) · [Research reference](https://doi.org/10.1017/CBO9780511470929.005)

<a id="step-moduli"></a>

### Ch. 7 · Blocks · Supply the square moduli

**Conditional proof** · Choose the two dyadic scales inside the cutoffs and balance the factors of the square part. Count compatible roots, subtract overlaps and large reciprocal-prime mass, then recover the factors to make the records distinct.

Uses [A scalar Frobenian mean](#step-frob)

[Paper source](../paper/sections/cross-scale.tex#L1) · [`CrossScale.scales`](../../box-congruences-and-moments/lean/BeyondBox/CrossScale/Main.lean#L65) · [`CrossBoxes.boxes`](../../box-congruences-and-moments/lean/BeyondBox/CrossBoxes/Main.lean#L92) · [`CrossModuli.supply`](../../box-congruences-and-moments/lean/BeyondBox/CrossModuli/Main.lean#L73)

<a id="step-early"></a>

### Ch. 7 · Removal · Count the regular rows

**Conditional proof** · Use Dirichlet approximation to turn excess discrepancy into a congruence on a short vector. Exclude that vector for the early tests by rational-root separation. Sum the local rejection costs.

Uses [Erdős–Turán discrepancy](#step-erdos-turan) · [Quadratic Weyl bound](#step-weyl)

[Paper source](../paper/sections/cross-distribution.tex#L1) · [`CrossDistribution.distribution`](../../box-congruences-and-moments/lean/BeyondBox/CrossDistribution/Main.lean#L51) · [`CrossSmall.not_resonant`](../../box-congruences-and-moments/lean/BeyondBox/CrossSmall/Short.lean#L39) · [`CrossPrime.lifts`](../../box-congruences-and-moments/lean/BeyondBox/CrossPrime/Lifts.lean#L43) · [`CrossCensus.census`](../../box-congruences-and-moments/lean/BeyondBox/CrossCensus/Main.lean#L62)

<a id="step-late"></a>

### Ch. 7 · Removal · Remove exceptional and large prime factors

**Conditional proof** · A resonant common prime divides a coordinate of an auxiliary vector. Count that prime together with the modulus and the root. Remove the large factors using the radical bound and recover each surviving row from its primitive candidate.

Uses [Small radicals](#step-rad)

[Paper source](../paper/sections/cross-exceptional.tex#L1) · [`CrossSmall.extract`](../../box-congruences-and-moments/lean/BeyondBox/CrossSmall/Main.lean#L25) · [`CrossExceptional.groups_eventually`](../../box-congruences-and-moments/lean/BeyondBox/CrossExceptional/Main.lean#L59) · [`CrossLarge.losses`](../../box-congruences-and-moments/lean/BeyondBox/CrossLarge/Main.lean#L85) · [`CrossOutput.survives`](../../box-congruences-and-moments/lean/BeyondBox/CrossOutput/Divisibility.lean#L26) · [`CrossOutput.output`](../../box-congruences-and-moments/lean/BeyondBox/CrossOutput/Main.lean#L79)

<a id="step-gain"></a>

### Ch. 7 · Main · Newly qualifying twists above 1/8

**Conditional proof** · Combine the arithmetic blocks and discard directions that participate in independent pairs. For two fixed cutoffs in [1/8, 0.1252] the increment has at least the leading order. If both coefficients exist, the second is larger.

Uses [Charge independent pairs](#step-pair-error) · [Supply the square moduli](#step-moduli) · [Count the regular rows](#step-early) · [Remove exceptional and large prime factors](#step-late)

[Paper source](../paper/sections/twist-crossing.tex#L1) · [`TwistCrossing.crossing`](../../box-congruences-and-moments/lean/BeyondBox/TwistCrossing/Main.lean#L35) · [`TwistCrossing.gain`](../../box-congruences-and-moments/lean/BeyondBox/TwistCrossing/Main.lean#L53) · [`TwistCrossing.strict`](../../box-congruences-and-moments/lean/BeyondBox/TwistCrossing/Main.lean#L62)

<a id="step-edge"></a>

### Ch. 7 · Limit · Beyond the determinant transition

**Open scope** · The increment between two cutoffs gives a lower bound. Existence and evaluation of the leading equivalent at a fixed cutoff above 1/8 remain open here.

Uses [One point through 1/8](#step-long-point) · [Newly qualifying twists above 1/8](#step-gain)

[Paper source](../paper/BeyondBoxCongruences.tex#L2603)


<a id="chapter-8"></a>

## 8. Further questions

[Jump to the chapter list](#find-a-proof)

<a id="step-frontier"></a>

### Ch. 8 · Tests · Separate selection, symmetry and cancellation

**Conditional proof** · Count whole orbits before transferring power estimates. The signed second-moment identity isolates the cross term a dispersion estimate would have to control.

Uses [Improved field lower bounds](#step-power)

[Paper source](../paper/sections/frontiers.tex#L63) · [`Frontiers.count_after_symmetries`](../../box-congruences-and-moments/lean/BeyondBox/Frontiers/Orbits.lean#L93) · [`Frontiers.leading_coefficient`](../../box-congruences-and-moments/lean/BeyondBox/Frontiers/Leading.lean#L69) · [`Frontiers.signed_identity`](../../box-congruences-and-moments/lean/BeyondBox/Frontiers/Energy.lean#L56) · [`Frontiers.cross_real`](../../box-congruences-and-moments/lean/BeyondBox/Frontiers/Energy.lean#L45)

<a id="step-square-test"></a>

### Ch. 8 · Open · A larger prescribed square

**Open scope** · A proof at κ = 8/5 would need to pass the analytic cutoff 25/16 while retaining the exact square part. Repetition control has its own threshold at two.

Uses [Separate selection, symmetry and cancellation](#step-frontier)

[Paper source](../paper/BeyondBoxCongruences.tex#L2668)

## Reproduce

Build the Lean library and regenerate this guide from the repository root.

```sh
cd box-congruences-and-moments/lean
lake build BeyondBox
cd ../../beyond-box-congruences/guide
python3 build.py --check
```

The paper-level dependencies come from `nodes.json`. Run `python3 build.py` after changes. Use Python 3.10 or newer. Compressed bytes can differ across zlib versions, so the check compares the decoded graph, the HTML reader and the guide.

Source links in the offline graph use [the recorded proof revision](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/tree/b843a3fbdd6b892d894d463fef1b7af3d9ab2db4).
