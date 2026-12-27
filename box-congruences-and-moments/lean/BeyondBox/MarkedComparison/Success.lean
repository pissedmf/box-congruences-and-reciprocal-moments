module

public import BeyondBox.MarkedComparison.Defect
public import BeyondBox.MarkedComparison.Inputs

/-!
# The marked comparison with explicit finite error
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι κ γ β τ : Type*} [Fintype ι] [Fintype κ] [Fintype β]
  {S : Search κ} {Ω : Finset (κ → ℕ)}

def repeatCost (s : ℤ) (X w w₀ : ℕ) (t : ℕ) (P : ℝ) :=
  (P * (X * (2 * (w₀:ℝ)⁻¹)) + (X : ℝ) * (1 + Real.log X) ^ (t ^ 2) / P) * amplitude w X s

/-- The success part of the comparison. The very same estimate applies to
a reserve atlas on the concatenated search. The row sums are indicators by
Atlas.row. The integer weight is the limit of the actual Euler products. -/
theorem success_comparison (A : Atlas S Ω ι γ β τ) {X w w₀ : ℕ} {s : ℤ} {P : ℝ}
    (hΩ : ∀ x ∈ Ω, (∏ i, x i) ∈ Icc 1 X)
    (hP : 0 < P) (hw : A.above w₀) (hw₀ : 1 ≤ w₀) (hwX : w₀ ≤ X)
    (hs : 0 < s.natAbs) (hsw : s.natAbs ≤ w)
    (hδ : displacement w (X*s.natAbs) ≤ 1/2)
    (I : ∀ u, ((A.cut u).chart (fun _ h => (mem_Icc.mp (hΩ _ h)).1)).Inputs s X w) :
    ∑ b, |∑ x : ↥Ω, (mangoldt s (∏ i, x.val i) - integerWeight s (∏ i, x.val i)) *
      A.K x.val b| ≤
        (∑ u ∈ A.index, (I u).cost) + repeatCost s X w w₀ (Fintype.card κ) P := by
  let D (n : ℕ) := mangoldt s n - integerWeight s n
  have hB (x : κ → ℕ) (hx : x ∈ Ω) : |D (∏ i, x i)| ≤ amplitude w X s :=
    mangoldt_weight_le (mem_Icc.mp (hΩ x hx)).2 (mem_Icc.mp (hΩ x hx)).1 hs
      (Nat.le_trans hs hsw) hδ
  have h := A.exact_comparison hw hw₀ hwX hΩ hP (amplitude_nonneg w X s) hB
  calc
    _ = ∑ b, |∑ x ∈ Ω, D (∏ i, x i) * A.K x b| := by
      refine sum_congr rfl fun b _ => congrArg abs ?_
      exact sum_attach Ω (fun x => D (∏ i, x i) * A.K x b)
    _ ≤ _ := h.trans (add_le_add (sum_le_sum fun u _ =>
      (I u).bound (Nat.le_trans hw₀ hwX) hs hsw hδ) le_rfl)

end BeyondBox.MarkedComparison
