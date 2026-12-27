# Results in the combined paper

[Paper](paper/BeyondBoxCongruences.pdf) · [Proof sketches](guide) · [Inputs](INPUTS.md) · [Verification](VERIFICATION.md)

These 32 entries follow the arguments in the combined paper. The labels in the first column let readers locate the source notes in the appendix. A01 is the earlier [Box paper](../box-congruences-and-moments), and B01 and B02 document the history of the revised argument B03. Only assertions made in the combined paper enter this index. Chapter 8 records deductions and questions across several entries.

Each link in the middle column leads to a proof sketch with Lean sources. The last column distinguishes what a theorem establishes from the inputs needed to apply it.

## Boxes, projections and sparse equations

| Reference | Proof steps | Scope |
| --- | --- | --- |
| **A02** · Ch. 1–2<br>Primitive products and translated divisor sums | [Visible points](guide#step-visible) · [Why representatives matter](guide#step-nonprimitive) · [Reduced divisor classes](guide#step-translate) · [Paths invisible to a linear map](guide#step-proper) | The visible count uses completion and the Box estimate. The separate divisor transfer assumes an open centered moment. |
| **A03** · Ch. 2<br>Products of progressions | [Overlapping measurements](guide#step-structured) · [Energy and the quarter threshold](guide#step-prog) | The progression estimate uses models and the covering theorem. The character sum adds a complete-moment estimate. |
| **A04** · Ch. 2<br>Reciprocal lists and bilinear sums | [Products and reciprocal moments](guide#step-applications) | The weighted moment and its bilinear consequence retain the measured-block assumptions. |
| **A05** · Ch. 2<br>Mixed norms, circles and rank | [Circles and mixed norms](guide#step-norm) | The norm estimates use the geometric comparison. The rank and length examples are finite deductions. |
| **A06** · Ch. 2–3<br>Overlapping measurements and sparse grids | [Simultaneous contact orders](guide#step-contacts) · [Geometric data for each support](guide#step-models) · [Lift a tuple to the support model](guide#step-realize) · [Arithmetic replacement in a chart](guide#step-chart) · [Overlapping measurements](guide#step-structured) · [Cubic thresholds and weighted observations](guide#step-sparse) | The arithmetic replacement and lift are proved. The compatible geometric presentations are inputs. |
| **A07** · Ch. 3<br>Cubic threshold and the cylinder example | [Cubic thresholds and weighted observations](guide#step-sparse) · [Exceptional loci on a grid](guide#step-jacobian) | The bound uses the sparse comparison and curve data. A cylinder supplies a lower example. |
| **A08** · Ch. 3<br>Plane area and expansion | [Family and deformation data](guide#step-plane-data) · [Local contact on the special fibre](guide#step-flags) · [Area estimate on path-free plane curves](guide#step-plane) · [Expansion outside affine compositions](guide#step-expansion) | The conditional proof joins the local obstruction, specialization, strict comparison and the passage to sets. |
| **A09** · Ch. 3<br>One structured set | [Structured sections of a surface](guide#step-surface) · [One structured input](guide#step-one) · [Balanced Gaussian progressions](guide#step-gaussian) | The surface result uses the plane theorem. General mixed energy is open. The Gaussian example has separate analytic hypotheses. |

## Pairs, correlations and gaps

| Reference | Proof steps | Scope |
| --- | --- | --- |
| **B03** · Ch. 4<br>Quadratic pair law and restricted divisors | [Divisor smoothing](guide#step-smooth) · [Products in a short rational arc](guide#step-rectangles) · [Pair correlation below type three](guide#step-pairs) · [Consecutive residue targets](guide#step-truelsen) | Two analytic estimates enter the fixed-scale conclusions, including Truelsen 2.2. |
| **B04** · Ch. 4<br>The continued-fraction criterion | [Large convergent jumps](guide#step-necessary) · [Continued-fraction criterion](guide#step-criterion) | Necessity and divergence use no analytic inputs. Sufficiency adds the unit rectangle estimate. |
| **B05** · Ch. 4<br>Shorter windows and blocks of targets | [Arcs shorter by logarithmic factors](guide#step-thin) | The proof adds Shiu’s estimate. The endpoint at a square root of the logarithm remains open here. |
| **B06** · Ch. 4<br>Fourth correlation and ordinary pairs | [Pair statistics and the fourth correlation](guide#step-counter) · [Ordinary pairs together with fourth-order failure](guide#step-simul) · [Repeated squares on rational grids](guide#step-multiplicity) | The counterexample and its dimension use no external estimate. Distribution of random-window counts is a separate question. |
| **B07** · Ch. 4<br>The scale spectrum | [Almost every coefficient](guide#step-almost) · [Dimension at a prescribed threshold](guide#step-spectrum) | The almost-sure law and upper dimensions are proved directly. The lower dimensions use mass transference. |
| **B08** · Ch. 4<br>Moving centers for a fixed coefficient | [Prefix estimates for two lists](guide#step-frequencies) · [A fixed coefficient and moving centers](guide#step-centers) · [Failure at every center](guide#step-obstruction) · [An upper estimate at all centers](guide#step-hooley) | The metric bounds and converse are direct. The all-center upper estimate uses two literature inputs. |
| **B09** · Ch. 4<br>Extreme spacings | [Circular minimum gaps](guide#step-pell) · [Two simultaneous differences](guide#step-billiard) | The two Pell constructions use no external estimate. |
| **B10** · Ch. 4<br>Metric gaps in the rectangular spectrum | [A large controlled multiplication table](guide#step-tables) · [Metric gap criterion](guide#step-law) · [Upper envelope](guide#step-miss) | Three estimates enter the lower-envelope criterion. The upper envelope remains open here. |

## Moments, local laws and exceptional sets

| Reference | Proof steps | Scope |
| --- | --- | --- |
| **C01** · Ch. 5<br>Modular mean values and exact equations | [From the jet map to the product](guide#step-jet-product) · [Logarithmic chart on each power-sum arc](guide#step-jet-chart) · [Regular and exceptional solutions](guide#step-momcount) · [Modular mean values](guide#step-mom) · [Diameter-independent counts](guide#step-exact) · [Centered sixth moments and quadratic pairs](guide#step-sixth) | The proof derives the product-jet estimate from jet-flatness. Resolution, graph and height inputs remain. A different sixth-moment premise in the pair reduction is open. |
| **C02** · Ch. 5<br>Average over translates | [Average over shifts of a hyperbola](guide#step-hyper) · [Transfer to one center](guide#step-xfer) | There are separate versions using the completed sum and the Box estimate. The proposed saving at a fixed center is open. |
| **C03** · Ch. 4<br>The shared frequency | [One frequency for all target pairs](guide#step-common) · [Two translated windows](guide#step-translate2) · [Bounded digits and the centered law](guide#step-digits) · [Adjacent weights change the variance](guide#step-adjacent) | The finite identities are direct. The two-translation estimate takes character and box bounds. |
| **C04** · Ch. 5<br>Varying the multiplier | [Varying the multiplier](guide#step-multi) · [Maximal twisted sums](guide#step-twisted) · [A signed test for Truelsen’s conjecture](guide#step-signed) · [A coefficient for all close approximants](guide#step-paths) · [Every coefficient at scale 11/10](guide#step-universal) | The direct estimate and selected paths are proved. The maximal estimate uses a twisted prefix bound. Truelsen 1.2 and the universal 11/10 problem remain open. |
| **C05** · Ch. 5<br>Lattice points in spherical caps | [Lattice points in spherical caps](guide#step-caps) | The comparison uses a curve estimate and the fixed resolutions with their height identities. |
| **C06** · Ch. 5<br>Spherical bands and restriction | [One band and a cover for two bands](guide#step-bands) · [Restriction and polynomial bands](guide#step-restriction) | The hypotheses depend on the dimension. The two-band argument gives a cover and leaves a count within its sections open. |
| **C07** · Ch. 5<br>Local laws for the Titchmarsh problem | [Labelled factors and higher powers](guide#step-tuples) · [Primary and reserve searches](guide#step-records) · [Uniform localized Titchmarsh law](guide#step-local) | The uniform argument constructs the search and sieve parameters from four stated analytic inputs. |
| **C08** · Ch. 5<br>Densities of random products | [Control nested digit constraints](guide#step-random) · [Sharp density thresholds for random products](guide#step-density) | The simultaneous density theorem and sharp threshold use no outside estimate. |
| **C09** · Ch. 5<br>The divisor profile | [A uniform local law for divisors](guide#step-profile) · [The critical divisor window fails](guide#step-critical) | The uniform law uses prime estimates and a coupling. The endpoint obstruction uses Erdős–Kac. |
| **C10** · Ch. 5<br>Restricted-prime minima | [Restricted-prime minima](guide#step-littlewood) · [One prime and absolute winning](guide#step-winning) · [Exact exponent for supported products](guide#step-supported) · [The homogeneous two-prime question](guide#step-twoprime) | The metric exponent and the one-prime game are proved. The homogeneous two-prime assertion remains open. |

## Fields, square divisors and twists

| Reference | Proof steps | Scope |
| --- | --- | --- |
| **D01** · Ch. 6<br>Small radicals and distinct twists | [Small radicals](guide#step-rad) · [Granville parameter counts](guide#step-gran) · [Distinct signed twists](guide#step-twists) | The proofs take height presentations and a translated lattice estimate. |
| **D02** · Ch. 6<br>New points in fixed degree | [Bound the discriminant height](guide#step-different) · [New points of fixed degree](guide#step-new) · [Abel slices and field density](guide#step-abel) | The geometric comparison needs models. The Abel refinement adds a projective estimate. |
| **D03** · Ch. 6<br>Connected specializations and unmarked fields | [Tame losses and repeated branches](guide#step-branch) · [Count connected specializations](guide#step-params) · [Distinct unmarked fields](guide#step-fields) · [A symmetric cover of degree six](guide#step-s3) | The field count uses local and global data. The numerical radius uses two separate interval enclosures. |
| **D04** · Ch. 6<br>Icosahedral families | [The geometric alternating group](guide#step-icosa) · [Weighted diagonals and the squarefree supply](guide#step-weighted) · [Prescribed quadratic quotient](guide#step-sign) · [Direct and wreath products](guide#step-products) | The geometric group is computed. The density bounds retain the cover, height and ramification inputs. |
| **D05** · Ch. 6<br>Prescribing a square divisor | [An explicit quintic order](guide#step-quintic) · [The translated cubics](guide#step-cubic-model) · [Large squares and repetitions](guide#step-tail) · [Improved field lower bounds](guide#step-power) · [Many unramified extensions](guide#step-many-fields) | The quintic example is proved. The lower bounds use standard curve and projection results, field theory, prime distribution and height models. |
| **D06** · Ch. 7<br>Small points on twists | [Distribution of exact square parts](guide#step-strata) · [Primitive parameter asymptotic](guide#step-parameters) · [Distinct twists with independent points](guide#step-rank) · [Four logarithms in the split example](guide#step-log) · [One-point count through 1/88](guide#step-short-point) · [One point through 1/8](guide#step-long-point) · [Newly qualifying twists above 1/8](guide#step-gain) · [Beyond the determinant transition](guide#step-edge) | The rank and one-point results have different hypotheses. New twists give an increment beyond 1/8, where the full equivalent is open. |

[Chapter 8](guide#chapter-8) separates the proved scale, symmetry and signed cancellation tests from the stronger estimates they motivate.
