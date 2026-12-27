module

public import BeyondBox.BranchFactors.Counting
public import BeyondBox.BranchFactors.Specialization
public import BeyondBox.BranchFactors.VectorPrecision
public import BeyondBox.BranchFactors.GoodDepth
public import BeyondBox.BranchFactors.Realization
public import BeyondBox.BranchFactors.Scaling
public import BeyondBox.BranchFactors.Forms

/-!
# Branch factors and the height cutoffs for specialization fields

The principal results are `radical_tail`, `Cover.height_discard`, `k_discard`,
`BranchData.positive_constant`, and the local precision theorem
`LocalForm.simultaneously`. The geometric model and specialization inputs remain
explicit. The module does not construct a regular cover or prove the
truncated height inequality.
-/
