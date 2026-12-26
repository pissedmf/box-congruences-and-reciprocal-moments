module

public import BeyondBox.Size.Candidates

/-!
# A finite obstruction to simultaneous approximation at positive order
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {k K L : Type*} [Field k] [Field K] [Field L] {r W : ℕ}

open BoxMoments BoxMoments.Scaling

variable (D : Scale L) (A : Subfield L)

variable {D A} {I : L} {δ : ℝ}

/-- Division by the common invariant takes an approximation into
the same residue class as the corresponding pure power. -/
theorem read (S : Submodule A L) (z : D.ring)
    (hI : ¬ D.high I δ)
    (h : ∃ y ∈ S, D.high (I * (z:L) - y) δ) :
    D.red z ∈ reduction D A (S.map (LinearMap.mulLeft A I⁻¹)) := by
  have hn : I ≠ 0 := fun hz => hI (by rw [hz]; exact D.zero _)
  obtain ⟨t,ht,hv⟩ := D.dual hI
  obtain ⟨y,hy,he⟩ := h
  have h₁ := D.mul hv he
  rw [mul_sub,inv_mul_cancel_left₀ hn] at h₁
  have hp : 0 < -t+δ := by linarith
  let a := D.inside (D.lower h₁ hp.le)
  have ha : D.red a = 0 := D.vanishes a _ hp h₁
  refine ⟨z-a,⟨y,hy,?_⟩,by rw [map_sub,ha,sub_zero]⟩
  exact (sub_sub_cancel (z:L) (I⁻¹*y)).symm

theorem Rows.worst (R : Rows D A r) (S : Submodule A L) [Module.Finite A S]
    (hk : Large (ground D A) W) (hI : ¬ D.high I δ)
    (hd : Module.finrank A S < r*W+1) :
    ∃ j : Choices r W, ∀ y ∈ S, ¬ D.high (I * (↑(candidates R.v j):L)^W - y) δ := by
  by_contra! h
  apply hd.not_ge
  refine (R.lower (S.map (LinearMap.mulLeft A I⁻¹)) hk ?_).trans (Submodule.finrank_map_le _ _)
  intro j
  apply read _ _ hI
  change ∃ y ∈ S, D.high (I * D.ring.subtype ((candidates R.v j)^W) - y) δ
  rw [map_pow]
  exact h j

end BeyondBox.Size
