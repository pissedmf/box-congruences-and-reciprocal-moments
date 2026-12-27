module

public import BeyondBox.TwistFrames.Mass

/-!
# Absolute convergence of the arithmetic sieve
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

variable (q : P n D.bad)

theorem ratio_summable (hd : 4*A^3+27*B^2 ≠ 0) :
    Summable (D.ratio q) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (L A B:ℝ)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [eventually_gt_atTop (m q)] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (D.ratio_nonneg ..)]
  by_cases hpr : p.Prime
  · have hn : ¬ p ∣ m q := fun h => hp.not_ge (Nat.le_of_dvd (m_pos q) h)
    rw [ratio,ite_eq_left hpr,Nat.factorization_eq_zero_of_not_dvd hn,
      zero_add,D.atom_zero,div_one,atom,ite_eq_right one_ne_zero,pow_one]
    refine (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))).trans ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (D.number_bound q hd hpr _)) (sq_nonneg _)
  · rw [ratio,ite_eq_right hpr]
    positivity

private theorem root_bound_at {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    rootCore z m k ≤ 1 / (m*(k:ℝ)^2) := by
  have hp : ∏ p ∈ (m*k).primeFactors, (1+1/(p:ℝ))⁻¹ ≤ 1 :=
    prod_le_one₀ (fun _ _ => by positivity) fun _ _ =>
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hz := z_range.1
  unfold rootCore
  refine (mul_le_of_le_one_right (by positivity) hp).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) z_range.2)
    (sq_nonneg _)).trans_eq ?_
  field_simp

theorem weighted_summable (hd : 4*A^3+27*B^2 ≠ 0) :
    Summable (D.weighted q) := by
  obtain ⟨C,hC,h⟩ := D.lift_subpower hd (by norm_num : (0:ℝ) < 1/2)
  have hm := m_pos q
  have hs := (Real.summable_nat_rpow.mpr
    (by norm_num : (1:ℝ)/2 - (↑(2:ℕ):ℝ) < -1)).mul_left (C*b D.r (R A B) q)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  rw [Real.norm_eq_abs,abs_of_nonneg (D.weighted_nonneg ..),weighted]
  refine (mul_le_mul_of_nonneg_left (root_bound_at hm hk) (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (h q k hk) (by positivity : 0 ≤
    1/((m q:ℝ)*(k:ℝ)^2))).trans_eq ?_
  rw [Real.rpow_sub_natCast (by positivity : (k:ℝ) ≠ 0)]
  field_simp

end Colors

end BeyondBox.TwistFrames
