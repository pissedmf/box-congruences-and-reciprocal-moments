module

public import BeyondBox.Limit.HeathBrown

/-!
# Exponent two and uniform homogeneous approximation
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

variable {α β σ b δ : ℝ}

/-- The upper half of the irrationality-exponent condition. -/
structure TypeTwo (α : ℝ) : Prop where
  irrational : Irrational α
  gap : ∀ δ : ℝ, 0 < δ → ¬ LiouvilleWith (2 + δ) α

theorem typeTwo_of_exponent (hi : Irrational α)
    (he : Limit.exponent α = (2 : ℝ)) : TypeTwo α := by
  refine ⟨hi, fun δ hδ h => ?_⟩
  have ht := Limit.le_exponent h
  rw [he, EReal.coe_le_coe_iff] at ht
  linarith

theorem TypeTwo.mul (h : TypeTwo α) {d : ℕ} (hd : 0 < d) : TypeTwo (α * d) :=
  ⟨h.irrational.mul_natCast hd.ne',
    fun δ hδ => mt (LiouvilleWith.mul_nat_iff hd.ne').mp (h.gap δ hδ)⟩

theorem TypeTwo.late (h : TypeTwo α) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ z : ℤ, (d : ℝ)^(-δ) ≤ d * |α * d - z| := by
  have hn : ¬ ∃ᶠ d : ℕ in atTop,
      ∃ z : ℤ, α ≠ z/d ∧ |α - z/d| < 1/(d : ℝ)^(2+δ) :=
    fun h' => h.gap δ hδ ⟨1, h'⟩
  filter_upwards [not_frequently.mp hn, eventually_gt_atTop 0] with d hh hd
  intro z
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : α ≠ z/d := by
    simpa using h.irrational.ne_rat ((z : ℚ) / d)
  have ht : 1/(d : ℝ)^(2+δ) ≤ |α - z/d| := le_of_not_gt fun e => hh ⟨z, hi, e⟩
  rw [sub_div' hp.ne', abs_div, abs_of_pos hp, rpow_add hp, rpow_two] at ht
  rw [rpow_neg hp.le]
  field_simp at ht ⊢
  linarith

/-- General C02 transfer range, including its right endpoint. -/
structure Admissible (σ b : ℝ) : Prop where
  pos : 0 < σ
  top : σ < 2
  lower : 1/2 < b
  upper : b ≤ 2/(2+σ)

theorem Admissible.bp (h : Admissible σ b) : 0 < b := by linarith [h.lower]

theorem Admissible.b1 (h : Admissible σ b) : b < 1 := by
  exact h.upper.trans_lt ((div_lt_one (by linarith [h.pos])).mpr (by linarith [h.pos]))

theorem Admissible.phase (h : Admissible σ b) : 2+σ ≤ 2*(1/b) := by
  have hu := (le_div_iff₀ (by linarith [h.pos] : 0 < 2+σ)).mp h.upper
  rw [← mul_div_assoc, le_div_iff₀ h.bp]
  linarith

theorem Admissible.cp (h : Admissible σ b) : 0 < 1-σ*b := by
  have hu := (le_div_iff₀ (by linarith [h.pos] : 0 < 2+σ)).mp h.upper
  linarith [h.lower]

theorem Admissible.c1 (h : Admissible σ b) : 1-σ*b < 1 :=
  sub_lt_self _ (mul_pos h.pos h.bp)

end BeyondBox.HyperTransfer
