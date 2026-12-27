# Verifying Beyond Box Congruences

[Lean sources at the verified revision](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/tree/b843a3fbdd6b892d894d463fef1b7af3d9ab2db4/box-congruences-and-moments/lean/BeyondBox) · [Result index](RESULTS.md) · [Hypotheses](INPUTS.md) · [Formalization metadata](../formalization.yaml)

This record concerns the `BeyondBox` library in [the shared Lake project](../box-congruences-and-moments/lean). It builds on `BoxMoments`. The original project has its own [verification record](../box-congruences-and-moments/lean/VERIFICATION.txt) and four independent Comparator targets. The Comparator comparison applies to those four earlier statements.

## Reproduce from the repository root

Use Git, [elan](https://github.com/leanprover/elan), and Python 3.10 or newer. The reference build used Lean 4.37.1 for x86-64 Linux and [Mathlib at 58f6e1ab](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

```sh
cd box-congruences-and-moments/lean
lake exe cache get
python3 scripts/verify_beyond.py
cd ../../beyond-box-congruences/guide
python3 build.py --check
```

Running `lake build` by itself selects the earlier library. [The script](../box-congruences-and-moments/lean/scripts/verify_beyond.py) builds `BeyondBox` explicitly. It imports every module with its private declarations, checks the dependencies of every constant, and replays the library with `leanchecker`. A missing module, a diagnostic at warning or error level, or a failed command stops the run. Replay uses one worker by default. For a lower-memory build, set `LEAN_NUM_THREADS=1`.

## Local check record · 27 December 2026

| Measure | BeyondBox |
| --- | ---: |
| Lean files including the import root | 3,269 |
| Source lines including comments and whitespace | 321,645 |
| Explicit top-level theorem and lemma declarations matched by the script | 14,752 |
| Public theorems including generated lemmas | 24,167 |
| Declarations adding axioms | 0 |
| Dependencies outside `Classical.choice`, `Quot.sound` and `propext` | 0 |

These counts include [four adapted CSLib Frontier modules](../box-congruences-and-moments/lean/BeyondBox/Vendor/VENDOR.md) with 1,862 lines and 55 explicit theorem or lemma declarations. The other 3,265 files account for 319,783 lines. Source size includes definitions, import statements, documentation and adaptations. It does not measure novelty.

The release was checked in two stages. The script completed on [the first revision](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/tree/97510b5b886fcd960ec20dedbd87e8d48ce69386) with 3,082 modules, including its root. The final revision kept the 3,081 non-root files unchanged. Source hashes were compared before adding 187 files. The updated library built and passed the all-constant audit. The new modules were replayed with `leanchecker` and their names compared with the expected set. The updated root consists only of imports, the module header and documentation. The reproduction command above replays the whole revision in one run.

## What the checks establish

For each declaration, Lean checks a proof of its formal type. A proposition supplied as an argument can be substantial even when the theorem uses only the standard axioms. The graph makes the quantifiers, input records and dependencies available for inspection. [The input guide](INPUTS.md) distinguishes results from the literature, additional geometric data and open estimates. An independent review of the match to the paper and original problems remains necessary.

The [dependency guide](guide) combines 170 selected steps and 395 printed statements with the project references extracted from the compiled terms. Its declaration count includes definitions and relevant Box dependencies, and omits some compiler-generated helpers. The graph builder validates references, checks source locations and rejects cycles in the curated outline. The [six arithmetic checks](checks) are separate programs. Two interval enclosures enter the numerical estimate for the symmetric cover as explicit hypotheses.
