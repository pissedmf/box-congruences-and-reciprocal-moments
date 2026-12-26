module

public import BeyondBox.Pairs.Saving

/-!
# Nested constraints, with each dimension charged once at each scale
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

variable {M α : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  (s : Finset α) (f : α → M →ₗ[ℝ] ℝ)

def width (U : Submodule ℝ M) (H : ℝ) : Prop :=
  ∃ R : Set M, Submodule.span ℝ R = U ∧
    ∀ v ∈ R, ((s.image fun i => f i v).card:ℝ) ≤ H

theorem nested {n : ℕ} (U W : Submodule ℝ M) (H q : ℝ)
    (p : Fin n → Submodule ℝ M)
    (hn : 0 ≤ H) (h : width s f U H)
    (hw : W ≤ U) (h₁ : finrank ℝ W = 1) (h₂ : (profiles s f W).card ≤ 1)
    (ha : Antitone p) (hl : ∀ i, W ≤ p i) (hu : ∀ i, p i ≤ U)
    (hc : ∀ i, width s f (p i) (H * exp (-q * (i.val+1)))) :
    ((profiles s f U).card:ℝ) ≤
      H ^ (finrank ℝ U-1) * ∏ i, exp (-q*((finrank ℝ (p i):ℝ)-1)) := by
  induction n generalizing U H with
  | zero =>
    obtain ⟨R,rfl,hr⟩ := h
    have he := measure_more s f W _ R hw rfl H hr
    rw [h₁] at he
    rw [Fintype.prod_empty,mul_one]
    exact he.trans (mul_le_of_le_one_left (by positivity) (by exact_mod_cast h₂))
  | succ n ih =>
    obtain ⟨R,he,hr⟩ := h
    have h₀ : width s f (p 0) (H * exp (-q)) := by simpa using hc 0
    have hb := ih (p 0) (H * exp (-q)) (fun i => p i.succ) (by positivity)
      h₀ (hl 0) (fun _ _ h' => ha (Fin.succ_le_succ_iff.mpr h'))
      (fun i => hl i.succ) (fun i => ha (Fin.zero_le i.succ)) (by
        intro i
        rw [mul_assoc,← exp_add]
        have h' := hc i.succ
        rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,
          show -q * (i.val + 1 + 1) = -q + -q * (i.val + 1:ℝ) by ring] at h'
        exact h')
    have hd : 1 ≤ finrank ℝ (p 0) := h₁.ge.trans (Submodule.finrank_mono (hl 0))
    have hf := Submodule.finrank_mono (hu 0)
    refine (measure_more s f (p 0) U R (hu 0) he H hr).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right hb (by positivity))
    rw [Fin.prod_univ_succ,mul_pow,← Real.exp_natCast_mul,Nat.cast_sub hd,Nat.cast_one,
      mul_comm ((finrank ℝ (p 0):ℝ)-1)]
    have hh : finrank ℝ U-1 = (finrank ℝ (p 0)-1) + (finrank ℝ U-finrank ℝ (p 0)) :=
      by omega
    rw [hh,pow_add]
    exact le_of_eq (by ring)

end BeyondBox.Pairs
