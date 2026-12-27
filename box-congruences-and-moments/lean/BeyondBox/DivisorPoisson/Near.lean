module

public import BeyondBox.DivisorPoisson.Divisors
public import BeyondBox.DigitMatrix.Column
public import BeyondBox.DigitMatrix.Projection

/-!
# Two bounds for one column of independent uniform digits
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Module

variable {r m : ℕ}

def near (r : ℕ) (ξ : Fin m → ℝ) (y : ℝ) :=
  univ.filter (fun v : Fin m → Fin (r+1) => |column r v ⬝ᵥ ξ| ≤ y)

def portion (r : ℕ) (ξ : Fin m → ℝ) (y : ℝ) :=
  ((near r ξ y).card : ℝ) * (↑(r+1 : ℕ) : ℝ)⁻¹ ^ m

theorem near_rank (r : ℕ) (ξ : Fin m → ℝ) (y : ℝ)
    (H : Submodule ℝ (Fin m → ℝ)) (hH : ∀ v ∈ near r ξ y, column r v ∈ H) :
    portion r ξ y ≤
      Real.exp (-Real.log (↑(r+1 : ℕ)) * ((m - finrank ℝ H : ℕ) : ℝ)) := by
  obtain ⟨s, hs, hinj⟩ := DigitMatrix.exists_projection H
  let f : ↥(near r ξ y) → (↥s → Fin (r+1)) := fun v i => v.val i
  have hf : Function.Injective f := by
    intro v w hvw
    have he := hinj _ (hH v v.property) _ (hH w w.property)
      (fun i hi => congrArg (digit r) (congrFun hvw ⟨i,hi⟩))
    refine Subtype.ext (funext fun i => ?_)
    by_contra h
    have ht := digit_sep r h
    have hh : digit r (v.val i) = digit r (w.val i) := congrFun he i
    norm_num [hh] at ht
  have hc : (near r ξ y).card ≤ (r+1) ^ finrank ℝ H := by
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hs] using
      Fintype.card_le_of_injective f hf
  have hm : finrank ℝ H ≤ m := by
    simpa [hs] using card_le_univ s
  unfold portion
  refine (mul_le_mul_of_nonneg_right (show (↑(near r ξ y).card : ℝ) ≤
    (↑(r+1 : ℕ) : ℝ)^finrank ℝ H by exact_mod_cast hc) (by positivity)).trans ?_
  rw [mul_comm (-Real.log _), Real.exp_natCast_mul, Real.exp_neg,
    Real.exp_log (by positivity), inv_pow, inv_pow, ← div_eq_mul_inv,
    ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
    Nat.add_sub_of_le hm]

theorem near_anti (hr : 0 < r) (hm : 0 < m) (ξ : Fin m → ℝ) (y : ℝ)
    (hξ : ∀ i, 2*y < |ξ i|) :
    portion r ξ y ≤ 4 / Real.sqrt m := by
  let q (_ : Fin m) (_ : Fin (r+1)) := (↑(r+1 : ℕ) : ℝ)⁻¹
  let a (i : Fin m) (d : Fin (r+1)) := digit r d * ξ i
  have ht (i : Fin m) : ∑ d, q i d = 1 := by
    simp only [q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hs (i : Fin m) (d : Fin (r+1)) : 1/2 ≤ 1 - q i d := by
    have hl : (2:ℝ) ≤ ↑(r+1:ℕ) := by exact_mod_cast (by omega : 2 ≤ r+1)
    have hl' := one_div_le_one_div_of_le (by norm_num) hl
    unfold q
    rw [one_div] at hl'
    linarith
  have ha (i : Fin m) (d e : Fin (r+1)) (h : d ≠ e) : y - -y < |a i d - a i e| := by
    unfold a
    rw [← sub_mul, abs_mul]
    exact lt_of_lt_of_le (by linarith [hξ i] : y - -y < |ξ i|)
      (le_mul_of_one_le_left (abs_nonneg _) (digit_sep r h))
  have hc := DigitMatrix.column_bound q (fun _ => 1/2) a (-y) y
    (fun _ _ => by unfold q; positivity) ht hs ha
  have hb : ((m:ℝ) * (1/2)) * portion r ξ y ≤ 2 * Real.sqrt m := by
    simpa only [portion, near, abs_le, dotProduct, column, Function.comp_apply,
      a, q, prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul] using hc
  have hm' : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hm']
  apply le_of_mul_le_mul_right _ hm'
  rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  nlinarith

end BeyondBox.DivisorPoisson
