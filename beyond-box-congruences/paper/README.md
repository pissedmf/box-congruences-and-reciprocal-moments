# Beyond Box Congruences

[Read the PDF](BeyondBoxCongruences.pdf) · [Main TeX file](BeyondBoxCongruences.tex) · [Proof sections](sections) · [Browse the proofs in Lean](../guide)

The reader’s guide gives three routes through the paper. Chapters 1–3 build on [Box Congruences and Reciprocal Moments](../../box-congruences-and-moments/paper). Chapter 4 treats quadratic differences. Chapter 5 covers mean values and local laws. Chapters 6–7 count distinct fields and twists. Chapter 8 collects limitations and new questions. The appendix identifies earlier drafts and [six independent computations](../checks).

The text follows the combined paper. Proof sections expand its arguments and record changes made during formalization. Named Lean results link to the [recorded proof revision](https://github.com/pissedmf/box-congruences-and-reciprocal-moments/tree/b843a3fbdd6b892d894d463fef1b7af3d9ab2db4). For details on the mathematical hypotheses see [the input guide](../INPUTS.md).

## Build the paper

Use a current TeX Live distribution with pdfLaTeX. Run the following commands in this directory, or copy `BeyondBoxCongruences.tex` and the entire `sections` folder together into an empty directory. No Lean installation, bibliography tool or network service is needed to typeset it.

```sh
export SOURCE_DATE_EPOCH=1798333200 FORCE_SOURCE_DATE=1 TZ=UTC
for run in 1 2 3
do
    pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode BeyondBoxCongruences.tex || exit 1
done
```

The reference build used pdfTeX 1.40.29 from TeX Live 2026. It produced 327 pages from 135 TeX files. Rebuilding from an extracted source archive gave the same PDF bytes. Font, package and engine versions can affect the bytes on another system.

The PDF contains 2,846 link annotations. Internal destinations, source paths and declaration lines were checked locally. External research links are provided for reference. The Lean checks are documented in [the verification record](../VERIFICATION.md).
