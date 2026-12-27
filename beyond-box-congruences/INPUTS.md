# How to read the hypotheses

[Results index](RESULTS.md) · [Proof graph and sketches](guide) · [Paper](paper/BeyondBoxCongruences.pdf) · [Build record](VERIFICATION.md)

A Lean theorem with type `P → Q` proves that `Q` follows from `P`. The hypotheses in `P` can include a published estimate, an entire geometric construction or a conjecture. Such an argument does not add an axiom to Lean. A successful axiom check cannot show that the intended example satisfies `P`.

In the [graph](guide), select a result and expand **Lean type and axioms**. For a proposition or a record, **Definition or field types** shows what that input requires when available. Follow a declaration to its source for the complete definition. The links below lead to named proof steps and the relevant references.

## Heights and geometric comparisons

**(V).** For a fixed geometric pair, use the truncated height inequality off a proper exceptional set. The [upstream development](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean) is pinned to a specific revision. [Sutherland’s report](https://math.mit.edu/~drew/vojta/) describes checks on its own toolchain. [Box](../box-congruences-and-moments/INPUTS.md) carries the statement as an argument and proves the degree-one specialization. Beyond reuses that comparison. A fixed-pair hypothesis, a choice of the pairs and compatibility of their heights are distinct requirements.

| Application | Proved here | Additional data needed |
| --- | --- | --- |
| [Overlapping measurements](guide#step-structured) | Arithmetic replacement, prime choice, lifting to given charts, partition and transfer. | [Support models](guide#step-models), including compatible resolution, determinant frames, restrictions, slope and reduction data. Set versions use [Green–Ruzsa](guide#step-cosets). |
| [Sparse equations](guide#step-sparse) | The path test, weighted observation bounds and the reduction to plane sections. | Uniform [curve and projection data](guide#step-sparse-charts), including Bertini and degree estimates. |
| [Plane estimate](guide#step-plane) | From a strict-box failure to a frozen deformation, a local contradiction, and the passage to sets. | [Compatible families and local charts](guide#step-plane-data), projective resultants, restriction and height data, and the additive covering result. |
| [Modular mean values](guide#step-mom) | The [product-jet calculation](guide#step-jet-product), [chart deduction](guide#step-jet-chart), exceptional descent and weighted moment bound. | [Davidson–Wooley](guide#step-jets-ref), [Mustaţă’s criterion](guide#step-jets-test), [log resolution frames and graph models](guide#step-chartmom). Exact equations also use a [specialization theorem](guide#step-mapping). |
| [Caps and bands](guide#step-caps) | Reduction to the diagonal comparison and control of exceptional sections. | [Curve bounds and resolutions](guide#step-curve), discrepancies and height identities. The two-band cover leaves a further counting question. |

The records contain compatibility conditions for the same family throughout a proof. References for individual ingredients do not supply all of these records in Lean. In particular, the geometric conclusions should not be cited as consequences of (V) alone.

## Analytic inputs and open estimates

* **Pairs at fixed scale.** [Two published estimates](rectangles.md#inputs-to-this-theorem) about reciprocal primes and divisor weights enter the rectangle theorem. The [application to the conjectures](quadratic.md) identifies the orientation, normalization and range. The [endpoint](endpoint.md) adds the unit modular rectangle bound for sufficiency. The [thin-window result](thin.md) also uses Shiu. The [fourth-correlation construction](correlations.md) and the [almost-sure variance argument](metric.md) do not need these estimates.
* **Gaps and moving centers.** [The lower-envelope criterion](guide#step-law) takes a ballot bound and a multiplication-table estimate in addition to the reciprocal-prime estimate. [Moving-center convergence](guide#step-centers) and the [converse](guide#step-obstruction) do not require the separate [all-center upper estimate](guide#step-hooley).
* **Local laws.** [The Titchmarsh argument](guide#step-local) takes the indicated shifted-prime estimate from [Hughes, Theorems 12 and 36](https://arxiv.org/pdf/2612.15815v1), a maximal Bombieri–Vinogradov estimate, the Mertens product bound and summatory Liouville cancellation. The [random product theorem](guide#step-density) is independent of those inputs. The [arithmetic transfer](guide#step-profile) takes estimates of Ford and Harper and a coupling. The [critical obstruction](guide#step-critical) takes the distinct-prime Erdős–Kac theorem.
* **Unresolved premises.** The [centered translation moment](guide#step-open-translate), [sixth moment](guide#step-sixth-open), [general mixed energy](guide#step-mixedenergy) and [signed cancellation](guide#step-universal) are open in this paper. Each implication using one of these estimates is a reduction. The [Gaussian example](guide#step-hecke) uses Hecke GRH and additional analytic inputs. [Character prefixes](guide#step-char) are separate hypotheses in the two-translation bound. The [maximal twisted estimate](guide#step-twisted) takes a [uniform prefix bound](guide#step-twisted-input). The paper derives this bound from Dirichlet GRH outside Lean.

## Fields and twists

[Small radicals](guide#step-rad) use fixed models on the line and for the diagonal comparison. The primitive vector counts use [Barroero–Widmer](guide#step-bw) for single translates. [New points](guide#step-new) also require quotient and support geometry, local discriminant data and height comparisons. The [Abel refinement](guide#step-abel) adds a separate [projective counting hypothesis](guide#step-projective) from a preprint. Any comparison with a family of fields requires a lower bound for the size of that family.

[Unmarked specializations](guide#step-fields) need geometric charts, local specialization and ramification data, and the identifications of equivalent covers. The [degree-six example](guide#step-s3) has a separate [numerical calculation](checks) with two interval premises. For the [prescribed-square result](guide#step-power) Lean obtains the estimates for the translated cubics from [curve and projection results](guide#step-cubic-bg). The field counts retain the height presentations for large squares and repetitions, prime distribution in a fixed progression and local field theory.

The following comparisons concern different counts. In the one-point problem $d>0$ is squarefree and the height threshold moves with $\log d$. The several-point problem uses $c\log X$ and independence modulo torsion.

| Claim | Inputs |
| --- | --- |
| [Split-cubic lower bound](guide#step-log) | The off-line quartic estimate of [Salberger, Theorem 0.5](https://doi.org/10.1112/plms.12508). The contradiction at $\alpha=1/240$ concerns the formulation in [Petit, arXiv version 3, p. 3](https://arxiv.org/pdf/2004.02500v3#page=3). |
| [One point through $1/88$](guide#step-short-point) | The uniform surface estimate and the number-field input identifying degree-one primes and Euler products for the irreducible factors. |
| [One point through $1/8$](guide#step-long-point) | The number-field data, (V), the binary radical presentations and [pair geometry](guide#step-point-geom). The proof uses a bound of order $X^{2/5}$ for directions charged to independent pairs. |
| [New twists between $1/8$ and $0.1252$](guide#step-gain) | The height and pair data, [fixed-cutoff Frobenian means](guide#step-frob), [Erdős–Turán](guide#step-erdos-turan) and [quadratic Weyl](guide#step-weyl). The proof supplies the arithmetic blocks. A full equivalent beyond $1/8$ remains open. |
| [Several points](guide#step-rank) | The Kummer and coincidence surface models, the correspondence with odd maps, chart transport, canonical height and specialization data, local measures and lattice comparison. The examples also use the specified Jacobian, Galois and polarization facts. |

The [history](../history.md) records advances in this project. Statements of priority, mathematical fidelity to a conjecture and independent verification of the input specializations call for separate review.
