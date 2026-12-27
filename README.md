# Box congruences and reciprocal moments

[Read the paper](box-congruences-and-moments/paper/BoxCongruences.pdf) · [Browse the proof guide](box-congruences-and-moments/guide) · [Download the interactive graph](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/raw/refs/heads/main/box-congruences-and-moments/guide/ProofGraph.html) · [Inspect the assumptions](box-congruences-and-moments/INPUTS.md)

How many points in a translated integer box have a prescribed product modulo $q$? How often do two tuples give the same sum of modular reciprocals?

For a unit product in a box of volume $M$, the paper obtains a bound of order $M^\varepsilon(1+M/q)$ in fixed dimension, assuming the truncated height inequality **(V)**. For reciprocal sums, even a small subset of the lists can force extra collisions. The paper studies how the conductors of these subsets affect the bound.

[Beyond Box Congruences](beyond-box-congruences) extends the Lean project to overlapping linear measurements, polynomial paths, [divisor smoothing](beyond-box-congruences/smoothing.md), [products in rational arcs](beyond-box-congruences/rectangles.md), [quadratic pair correlation](beyond-box-congruences/quadratic.md), [the exact continued-fraction criterion](beyond-box-congruences/endpoint.md), [shrinking windows](beyond-box-congruences/thin.md) and [the exact spectrum of pair scales](beyond-box-congruences/metric.md). The [higher-correlation counterexample](beyond-box-congruences/correlations.md) treats the all-orders conjecture of Rudnick, Sarnak and Zaharescu. The construction yields a set of dimension $3/4$ on which the ordinary pair law holds and fourth-order correlation fails. The fixed-scale results derive the proposed resolutions of Heath-Brown's Conjecture 1 and Truelsen's Conjecture 2.2 from two explicitly stated published estimates. The [project history](history.md) records what changed and which questions remain open.

The [moving-target theorem](beyond-box-congruences/targets.md) fixes the irrational coefficient and varies the center. [Smallest gaps](beyond-box-congruences/spacing.md) describes the two Pell constructions and the metric criterion for the rectangular spectrum.

## Explore the proofs

| Start here | What to look for |
| --- | --- |
| [Paper and sources](box-congruences-and-moments/paper) | Page 2 gives the proof outline. Section 14 connects the six drafts to the checked statements. |
| [Main Lean development](box-congruences-and-moments) | Polynomial path tests, interpolation, geometric arguments, point counts and reciprocal moments. |
| [Modular hyperbolas](modular-hyperbolas-lean) | The earlier translated-box problem and its [companion proof](modular-hyperbolas-lean/Companion.lean). |
| [All 37 numbered items](box-congruences-and-moments/guide#numbered-results) | A proof sketch for each item, its assumptions and links to Lean. |
| [Remaining obligations](box-congruences-and-moments/guide#what-remains-outside-lean) | The six kinds of geometric data, an unfinished step in the earlier argument and the open mixed-conductor case. |

Save the interactive graph and open it in a browser. Choose a paper result to see its proof sketch. Select a Lean declaration and use **Trace to inputs** to follow references through its statement and proof.

## What Lean checks

Four [independent statements](box-congruences-and-moments/lean/Challenge.lean) have [proofs over Mathlib](box-congruences-and-moments/lean/Solution.lean) without the height hypothesis. They cover a finite path test, a uniform $p$-adic leading-ratio bound, a simultaneous lower bound for all subsets, and long periods at three fifth powers. The last result describes a limitation of one projection method.

The main geometric deductions are **conditional**. The [expanded statements](box-congruences-and-moments/lean/Audit.lean) specify their hypotheses. The project takes the upstream height theorem as an input and checks its specialization. It constructs the clustered expansions and arithmetic models from the specified geometric data. The [companion argument](box-congruences-and-moments/guide#comparing-the-two-translated-box-proofs) avoids the earlier unproved geometric alternative.

## Reproduce

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. Both projects pin Lean 4.37.1 and the same Mathlib revision.

```sh
git clone https://github.com/pissedmf/box-congruences-and-reciprocal-moments.git
cd box-congruences-and-reciprocal-moments
(cd box-congruences-and-moments/lean && lake exe cache get && python3 scripts/verify.py)
(cd modular-hyperbolas-lean && lake exe cache get && python3 scripts/verify.py)
(cd modular-hyperbolas-lean && python3 scripts/verify_companion.py)
```

See the [main verification record](box-congruences-and-moments/lean/VERIFICATION.txt), [companion record](modular-hyperbolas-lean/VERIFICATION.txt), [Comparator instructions](box-congruences-and-moments/lean#reproduce), [numerical examples and paper build](box-congruences-and-moments#reproduce) and [graph regeneration instructions](box-congruences-and-moments/guide#regenerating-the-graph).

## Credits and source

Aditya Bhattad ([@pissedmf](https://github.com/pissedmf)) supplied the manuscripts and directed the project. He credits 6.3 Astra with the primary mathematical research. OpenAI Codex (GPT-6) prepared the integrated exposition, Lean development and automated checks. See the [source concordance](box-congruences-and-moments/paper/sections/notes.tex), [formalization metadata](box-congruences-and-moments/lean/formalization.yaml) and [license](LICENSE).

The two project directories were copied from [the verified source revision](https://github.com/pissedmf/optimizationproblems/commit/ee56274d6b75b64cc3e593c0f68ef1b9d09df380). The [standalone edition](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/tree/8d74e736cb2b3764761c50c297af579a08061c58) preserves the original Lean sources.
