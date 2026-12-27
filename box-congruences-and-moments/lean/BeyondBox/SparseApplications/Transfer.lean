module

public import BeyondBox.SparseApplications.Scalar
public import BeyondBox.ArithmeticChart.Comparison

/-!
# The scalar comparison supplied by the measured-block theorem
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.Height BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.SparseApplications

open BoxMoments.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Finset (ι → ℕ)}
  {pairs : Datum → Prop} {K ε : ℝ}

/-- Height and progression-cover inputs for a scalar support. The digit
dimensions and enclosure constants can depend on the doubling bound. -/
def ScalarSource (pairs : Datum → Prop) (Λ : Finset (ι → ℕ)) (K : ℝ) :=
  ∃ (D : ι → Type) (_ : ∀ i, Fintype (D i)) (_ : ∀ i, DecidableEq (D i))
    (d : ℕ) (C : ι → ℝ) (hw : Path.Window Λ),
    Degree Λ d ∧ (single hw).Realizations pairs D d ∧
    (∀ i, 0 ≤ C i) ∧ ProgressionCover D (Singles ι) C K

theorem scalar_transfer (hV : Truncated pairs) (hs : ScalarSource pairs Λ K)
    (he : 0 < ε) : ScalarInput Λ K ε := by
  obtain ⟨D,hD,hD',d,C,hw,hd,hm,hc,hcover⟩ := hs
  exact transfer he hc hcover
    (ArithmeticChart.measured (single hw) hV hm hd (presents_scalar hw) he)

end BeyondBox.SparseApplications
