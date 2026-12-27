module

public import BeyondBox.GranvilleTwists.RationalGroup
public import BeyondBox.GranvilleTwists.Cutoff
public import BeyondBox.RadicalBound.Tail

/-!
# Finiteness of bounded-height and fixed-kernel argument sets
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.RadicalBound
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A : Type*} {H : A → ℝ} {F : A → ℤ} {n j : ℕ}

/-- No separate arithmetic Northcott or Faltings input is needed for
these two finiteness assertions. -/
theorem finite_height (g : Growth H (fun x ↦ (F x).natAbs) n)
    (hd : Density H (fun x ↦ (F x).natAbs) n j) (P : ℝ) :
    {x | H x ≤ P}.Finite := by
  exact (hd.bounded_finite g (max 1 P) (le_max_left _ _)).subset
    fun x hx ↦ (show H x ≤ P from hx).trans (le_max_right _ _)

theorem finite_twists (g : Growth H (fun x ↦ (F x).natAbs) n)
    (hd : Density H (fun x ↦ (F x).natAbs) n j)
    (hp : Pointwise H (fun x ↦ (F x).natAbs) n j)
    (hj : 0 < j) (hn : 2*j < n) : FiniteTwists F := by
  intro d
  let T := max 1 (d.natAbs:ℝ)
  have ht : 1 ≤ T := le_max_left _ _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine (hd.kernel_finite (kernel := fun x ↦ (kernel (F x)).natAbs)
    (m := squarePart ∘ F) hp g (fun x ↦ natAbs_decomp (F x)) hj hn
      (fun _ ↦ True) T ht).subset ?_
  intro x hx
  change kernel (F x) = d at hx
  refine ⟨?_,trivial⟩
  rw [hx]
  exact (show (d.natAbs:ℝ) ≤ T from le_max_right _ _).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le ht hn')

end BeyondBox.GranvilleTwists
