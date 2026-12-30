# Beyond Box Congruences

[Read the paper](paper/BeyondBoxCongruences.pdf) · [Latest Hexagon record](https://hexagonmath.org/2612.09630) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.09630)

The [30 December revision](../history.md) specifies $d\ge3$ for the Zhang–Zhu one-band bound and [compares the new-point estimates with prior work](../landmarks.md#new-points). The theorem statements and Lean proofs are unchanged.

[Landmark results](../landmarks.md) · [Index of results](RESULTS.md) · [Proof guide](guide) · [Download the interactive graph](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/raw/refs/heads/main/beyond-box-congruences/guide/ProofGraph.html) · [Inputs](INPUTS.md) · [History](../history.md)

The starting point is the [Box estimate](../box-congruences-and-moments) for a product in one residue class. Three questions lead beyond it. What if several measurements share variables? What precision survives when we add together many nearby counts? When do two parameters name the same object?

This edition follows the **combined paper**. Its [32 entries](RESULTS.md) organize the results from that text. The underlying drafts provide proof details and references. The [Lean library](../box-congruences-and-moments/lean/BeyondBox.lean) imports Box directly. The moving-center argument also uses [interval estimates adapted from CSLib Frontier](../box-congruences-and-moments/lean/BeyondBox/Vendor/VENDOR.md).

## Where to start

| Chapter | Question | Proof sketches |
| --- | --- | --- |
| [1](guide#chapter-1) | How much does one congruence control? | [Visible points](guide#step-visible) · [Transfer to divisor sums](guide#step-translate) |
| [2](guide#chapter-2) | How can a progression hide a polynomial path? | [Ranks of directions](guide#step-proper) · [Overlapping measurements](guide#step-structured) · [Products and moments](guide#step-applications) |
| [3](guide#chapter-3) | When can the area of a planar box control a curve count? | [Contact and motion](guide#step-relation) · [Local obstruction](guide#step-flags) · [Area estimate](guide#step-plane) |
| [4](guide#chapter-4) | Can a sequence have Poissonian pairs and fail at fourth order? | [Fixed-scale law](guide#step-pairs) · [Simultaneous construction](guide#step-simul) · [Extreme gaps](guide#step-law) |
| [5](guide#chapter-5) | Which local counts follow from averages? | [Power sums](guide#step-mom) · [Spherical caps](guide#step-caps) · [Titchmarsh problem](guide#step-local) · [Random products](guide#step-density) · [Divisors](guide#step-profile) |
| [6](guide#chapter-6) | How often do two specializations give isomorphic fields? | [New points](guide#step-new) · [Unmarked fields](guide#step-fields) · [Prescribed square divisors](guide#step-power) · [Unramified extensions](guide#step-many-fields) |
| [7](guide#chapter-7) | How many twists have small points? | [Independent points](guide#step-rank) · [The logarithmic exponent](guide#step-log) · [One-point count](guide#step-long-point) · [Increment above 1/8](guide#step-gain) |
| [8](guide#chapter-8) | What can an obstruction tell us? | [Tests and limitations](guide#step-frontier) · [Open questions](guide#step-square-test) |

### Reading a statement

The [counterexample](correlations.md) to the all-orders assertion of Rudnick, Sarnak and Zaharescu uses no external mathematical estimate. The [quadratic pair theorem](quadratic.md) uses two results from the literature. The [plane theorem](guide#step-plane) also requires a family of compatible geometric models. A [translation moment](guide#step-open-translate) used in a different deduction is an open problem.

The [input guide](INPUTS.md) distinguishes these cases. For the complete hypotheses select **Lean type and axioms** in the downloaded graph, or follow the links in the [text guide](guide). The graph distinguishes the paper’s proof outline from references extracted directly from Lean.

### Further reading on Chapter 4

[Divisor smoothing](smoothing.md) · [Rational rectangles](rectangles.md) · [Quadratic pairs](quadratic.md) · [Continued fractions](endpoint.md) · [Shrinking windows](thin.md) · [Higher correlations](correlations.md) · [Metric spectrum](metric.md) · [Moving centers](targets.md) · [Smallest gaps](spacing.md)

## Reproduce

From the repository root, with [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later installed, run

```sh
cd box-congruences-and-moments/lean
lake exe cache get
python3 scripts/verify_beyond.py
```

[Lean build and replay](VERIFICATION.md) · [Paper sources](paper) · [Rebuild the graph](guide#reproduce) · [Six numerical checks](checks) · [Formalization metadata](../formalization.yaml)

## Contributions

**Aditya Bhattad** directed the project and supplied the manuscripts. He credits **6.3 Astra** with the primary mathematical research. **OpenAI Codex (GPT-6)** developed the Lean proofs and checks, revised the exposition and supplied alternative arguments during formalization. The work has not received a complete independent human review.
