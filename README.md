# Box congruences and reciprocal moments

How many tuples in a box have the same product modulo $q$? Can the fractional parts of $\alpha n^2$ have Poissonian pairs and still fail a fourth-order test? How many distinct number fields remain when different parameters describe the same field?

[**Read the landmark results**](landmarks.md) · [Three-page PDF](ResearchHighlights.pdf) · [Development history](history.md) · [Reproduce the checks](#reproduce-the-checks)

## Which problems do the papers address?

The table lists the papers’ claims. The [detailed summary](landmarks.md) links each question to its original formulation, the relevant theorem and the Lean proof guide. **(V)** denotes the fixed-pair truncated height inequality. The deductions using it also require the geometric data specified in the guides.

| Question | Claimed result | Basis of the deduction |
| --- | --- | --- |
| [Rudnick, Sarnak and Zaharescu](landmarks.md#higher-correlations) | A counterexample to their all-orders prediction for quadratic sequences. Pairs are Poissonian on the same set of Hausdorff dimension $3/4$ where fourth correlation fails. | Lean proof without an external estimate |
| [Peres, Simon and Solomyak, Question 1](landmarks.md#random-series) | The exact threshold for an interval in a random digit image, including the boundary case. A second threshold governs bounded densities. | Lean proof without an external estimate |
| [Heath-Brown, Conjecture 1](landmarks.md#quadratic-pairs) | The quadratic pair law extends to irrationality exponent below $3$. A separate criterion treats the endpoint. | Two published estimates for the first result, a third for the criterion |
| [Truelsen, Conjecture 2.2](landmarks.md#restricted-divisors) | The restricted divisor asymptotic holds without the rational-type condition in the stated range. Conjecture 1.2 remains open here. | Same two estimates as the pair law |
| [Aistleitner, El-Baz and Munsch, prediction (13)](landmarks.md#smallest-gaps) | The lower envelope for the least gap in a rectangular billiard spectrum, with a sharp iterated logarithm. | Three published estimates |
| [Cilleruelo and Garaev, Conjectures 1, 2 and 4](landmarks.md#products-in-boxes) | The bound for all moduli implies their two- and three-factor counts and the size of a product of three intervals. | Consequences of Box Corollary 1.2 under (V) |
| [Bourgain and Rudnick, Zhang and Zhu, Huang and Zhang](landmarks.md#spherical-lattice-points) | The spherical cap bound, the single-band estimate for $d\ge3$ and the straight-segment restriction estimate, respectively. | (V), resolution data and a uniform curve estimate |
| [Granville, Conjecture 1(i) and (ii)](landmarks.md#distinct-twists) | Asymptotics with power savings for distinct twists with an integral or rational point. | (V), height and counting inputs |
| [Khawaja and Siksek, Conjecture 3](landmarks.md#new-points) | A power saving for the proportion of fields supporting a new point in each fixed degree over $\mathbb Q$. [Barcau and Țurcaș](https://arxiv.org/pdf/2612.34903#page=1) prove quadratic density zero unconditionally over every number field. | (V), geometric and field-count inputs |
| [König and Legrand, Question 1.1](landmarks.md#specialization-fields) | A count of distinct specializations gives density zero for the covers and groups with sufficient field counts. | (V), cover data and a lower bound for all fields of the group |
| [Petit, arXiv v3](landmarks.md#small-points) | Four powers of the logarithm in a lower bound conflict with the stated cubic logarithm for a specific split cubic. | Salberger’s estimate for quartic surfaces |

The papers also give [weighted reciprocal moment bounds](landmarks.md#reciprocal-moments), [local laws and expansion estimates](landmarks.md#other-advances), [lower bounds for icosahedral fields](landmarks.md#icosahedral-fields) and [counts of twists carrying independent small points](landmarks.md#small-points).

## Papers and Lean proofs

| Paper | Results and assumptions | Proofs |
| --- | --- | --- |
| [Box Congruences and Reciprocal Moments](box-congruences-and-moments/paper/BoxCongruences.pdf) · [hexagon:2612.09620v2](https://hexagonmath.org/2612.09620v2) | [37 numbered results](box-congruences-and-moments/guide#numbered-results) · [Geometric inputs](box-congruences-and-moments/INPUTS.md) | [Lean](box-congruences-and-moments/lean/BoxMoments) · [Proof guide](box-congruences-and-moments/guide) · [Download graph](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/raw/refs/heads/main/box-congruences-and-moments/guide/ProofGraph.html) |
| [Beyond Box Congruences](beyond-box-congruences/paper/BeyondBoxCongruences.pdf) · [Latest Hexagon record](https://hexagonmath.org/2612.09630) | [32 entries in the combined paper](beyond-box-congruences/RESULTS.md) · [Hypotheses](beyond-box-congruences/INPUTS.md) | [Lean](box-congruences-and-moments/lean/BeyondBox) · [Proof guide](beyond-box-congruences/guide) · [Download graph](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/raw/refs/heads/main/beyond-box-congruences/guide/ProofGraph.html) |

Open a downloaded graph in a modern browser. Choose a result for a proof sketch. Select a Lean declaration and use **Trace to inputs** to follow references through its type and proof. For a quick overview, the [project history](history.md) records the changes in the arguments and the scope of the proposed problem resolutions.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. Both papers use the same Lean 4.37.1 project. The earlier modular-hyperbola project has its own Lake configuration.

```sh
git clone https://github.com/pissedmf/box-congruences-and-reciprocal-moments.git
cd box-congruences-and-reciprocal-moments
cd box-congruences-and-moments/lean
lake exe cache get
python3 scripts/verify.py
python3 scripts/verify_beyond.py
cd ../../modular-hyperbolas-lean
lake exe cache get
python3 scripts/verify.py
python3 scripts/verify_companion.py
```

The [Box verification record](box-congruences-and-moments/lean/VERIFICATION.txt), [Beyond verification record](beyond-box-congruences/VERIFICATION.md) and [companion record](modular-hyperbolas-lean/VERIFICATION.txt) describe their different scopes. Four [independent Box targets](box-congruences-and-moments/lean/Challenge.lean) have [solutions](box-congruences-and-moments/lean/Solution.lean) over Mathlib and [separate comparison instructions](box-congruences-and-moments/lean#reproduce). The height theorem and other research inputs appear as explicit arguments where used. Kernel checks do not establish that those arguments apply to a particular example.

## Contributions and sources

**Aditya Bhattad** ([@pissedmf](https://github.com/pissedmf)) supplied the manuscripts and directed the project. He credits **6.3 Astra** with the primary mathematical research. **OpenAI Codex (GPT-6)** prepared the Lean development, checks and revised exposition and developed alternative proofs. These are proposed mathematical results. Independent review of the correspondence between statements, proofs and cited inputs remains important.

[License](LICENSE) · [Box metadata](box-congruences-and-moments/formalization.yaml) · [Beyond metadata](formalization.yaml) · [Predecessor](https://github.com/pissedmf/optimizationproblems/commit/ee56274d6b75b64cc3e593c0f68ef1b9d09df380) · [First standalone edition](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/tree/8d74e736cb2b3764761c50c297af579a08061c58)
