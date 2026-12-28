# Box congruences and reciprocal moments

How many points of a translated integer box can have the same product modulo $q$? The first paper studies this question and the related counts for sums of reciprocals. The second asks when short intervals have the expected number of points and when different parameters describe the same number field or twist.

| Paper | Results and assumptions | Proofs |
| --- | --- | --- |
| [Box Congruences and Reciprocal Moments](box-congruences-and-moments/paper/BoxCongruences.pdf) · [hexagon:2612.09620v1](https://hexagonmath.org/2612.09620v1) | [37 numbered results](box-congruences-and-moments/guide#numbered-results) · [Geometric inputs](box-congruences-and-moments/INPUTS.md) | [Lean](box-congruences-and-moments/lean/BoxMoments) · [Proof guide](box-congruences-and-moments/guide) · [Download graph](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/raw/refs/heads/main/box-congruences-and-moments/guide/ProofGraph.html) |
| [Beyond Box Congruences](beyond-box-congruences/paper/BeyondBoxCongruences.pdf) · [hexagon:2612.09630v1](https://hexagonmath.org/2612.09630v1) | [32 entries in the combined paper](beyond-box-congruences/RESULTS.md) · [Hypotheses](beyond-box-congruences/INPUTS.md) | [Lean](box-congruences-and-moments/lean/BeyondBox) · [Proof guide](beyond-box-congruences/guide) · [Download graph](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/raw/refs/heads/main/beyond-box-congruences/guide/ProofGraph.html) |

Open a downloaded graph in a modern browser. Choose a result for a proof sketch. Select a Lean declaration and use **Trace to inputs** to follow references through its type and proof. For a quick overview, the [project history](history.md) records the changes in the arguments and the scope of the proposed problem resolutions.

## Three ways into the mathematics

* **Counting in boxes.** In fixed dimension, the unit-product bound has order $M^\varepsilon(1+M/q)$ for a box of volume $M$. The [argument](box-congruences-and-moments) assumes a truncated height inequality (V) and compatible geometric data. The [companion proof](modular-hyperbolas-lean/Companion.lean) avoids an unresolved geometric alternative in the [earlier project](modular-hyperbolas-lean).
* **Pairs and higher correlations.** Two analytic estimates enter the proposed resolutions of [Heath-Brown’s Conjecture 1 and Truelsen’s Conjecture 2.2](beyond-box-congruences/quadratic.md). A [different argument](beyond-box-congruences/correlations.md) constructs a set of dimension $3/4$ on which the ordinary pair law holds and fourth correlation fails. That construction needs no external estimate. The wider Truelsen conjecture remains open here.
* **Counting distinct objects.** Compare the [count of unmarked specializations](beyond-box-congruences/guide#step-fields) with the [count of twists with several independent points](beyond-box-congruences/guide#step-rank). Both arguments remove coincidences before dividing by a finite symmetry group. The [field and twist hypotheses](beyond-box-congruences/INPUTS.md#fields-and-twists) specify the extra geometric and arithmetic data.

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
