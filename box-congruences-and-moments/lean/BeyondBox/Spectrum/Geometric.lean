module

public import BeyondBox.Spectrum.Checks

/-!
# Summing reciprocal widths over a mesh
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

def geometric (γ : ℝ) := γ/(γ-1)

theorem geometric_pos (hg : 1 < γ) : 0 < geometric γ :=
  div_pos (zero_lt_one.trans hg) (sub_pos.mpr hg)

theorem mesh_sum (hg : 1 < γ) (hx : 0 ≤ X) :
    ∑ i ∈ mesh γ X, γ^i ≤ geometric γ * X := by
  have h₀ := zero_lt_one.trans hg
  rcases (mesh γ X).eq_empty_or_nonempty with he | hn
  · rw [he,sum_empty]
    exact mul_nonneg (geometric_pos hg).le hx
  let m := (mesh γ X).max' hn
  have hl := ((mesh_iff hg).mp (max'_mem _ hn)).2
  have hm : mesh γ X ⊆ range (m+1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ i hi))
  refine (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity : ∀ i ∈ range (m+1),
    i ∉ mesh γ X → 0 ≤ γ^i)).trans ?_
  rw [geom_sum_eq hg.ne',pow_succ,geometric,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by change γ^m ≤ X at hl; nlinarith) (by linarith)

theorem mesh_power (hg : 1 < γ) (hx : 0 < X) (hd : D ≤ 1) :
    ∑ i ∈ mesh γ X, (γ^i)^(2-D) ≤ geometric γ * X^(2-D) := by
  have h₀ := zero_lt_one.trans hg
  have he (a : ℝ) (ha : 0 < a) : a^(2-D) = a*a^(1-D) := by
    rw [show 2-D=1+(1-D) by ring,rpow_add ha,rpow_one]
  refine le_trans ?_ (show (∑ i ∈ mesh γ X, γ^i) * X^(1-D) ≤ _ from
    (mul_le_mul_of_nonneg_right (mesh_sum hg hx.le) (by positivity : 0 ≤ X^(1-D))).trans
      (le_of_eq (by rw [he X hx,mul_assoc])))
  rw [sum_mul]
  exact sum_le_sum fun i hi => by
    rw [he _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      ((mesh_iff hg).mp hi).2 (by linarith)) (by positivity)

theorem mesh_card (hg : 1 < γ) (hj : 0 < j) (hx : X ≤ (γ^j)^2) :
    ((mesh γ X).card:ℝ) ≤ 3*j := by
  have h : mesh γ X ⊆ range (3*j) := by
    intro i hi
    have he := ((mesh_iff hg).mp hi).2.trans hx
    rw [← pow_mul,pow_le_pow_iff_right₀ hg] at he
    exact mem_range.mpr (by omega)
  have he := card_le_card h
  rw [card_range] at he
  exact_mod_cast he

theorem span (hg : 1 < γ) (h₂ : γ ≤ 2) (hl : j ≤ m) (hu : m ≤ j+1) :
    γ^j ≤ (size γ m:ℝ) ∧ (size γ m:ℝ) ≤ 4*γ^j := by
  have hp := zero_lt_one.trans hg
  obtain ⟨ha,hb⟩ := grid_size hg m
  refine ⟨(pow_le_pow_right₀ hg.le hl).trans ha,hb.trans ?_⟩
  have he := pow_le_pow_right₀ hg.le hu
  rw [pow_succ] at he
  nlinarith [pow_pos hp j]

end Spectrum

end BeyondBox.Pairs
