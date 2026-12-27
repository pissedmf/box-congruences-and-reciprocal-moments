module

public import BeyondBox.CommonFrequency.Abel

/-!
# Transferring linear and square-root prefix estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {H T N : ℕ} {A B C : ℝ} {f : ℕ → ℝ}

theorem sqrt_lower (n : ℕ) :
    Real.sqrt n ≤ ∑ j ∈ segmentN n, 1 / Real.sqrt j := by
  have hl (j : ℕ) (hj : j ∈ segmentN n) : 1 / Real.sqrt n ≤ 1 / Real.sqrt j := by
    have hp := (mem_Icc.mp hj).1
    exact one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (mem_Icc.mp hj).2))
  refine le_trans ?_ (sum_le_sum hl)
  rw [sum_const,nsmul_eq_mul,segment_card,mul_one_div]
  by_cases hn : n = 0
  · simp [hn]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < Real.sqrt n)).mpr
    (by rw [← sq,Real.sq_sqrt (Nat.cast_nonneg _)])

theorem linear_prefix (H T : ℕ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ n ∈ segmentN N, ∑ j ∈ segmentN n, f j ≤ C + A * n) :
    ∑ j ∈ segmentN N, damp H T j * f j ≤
      H*C + T*A*harmonic N := by
  have he (n : ℕ) (hn : n ∈ segmentN N) :
      ∑ j ∈ segmentN n, f j ≤ ∑ j ∈ segmentN n, ((if j = 1 then C else 0)+A) := by
    have hm : 1 ∈ segmentN n := mem_Icc.mpr ⟨le_rfl,(mem_Icc.mp hn).1⟩
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,segment_card,sum_ite_eq',ite_eq_left hm]
    exact (h n hn).trans_eq (by ring)
  by_cases hN : N=0
  · simp [hN,harmonic,segmentN,mul_nonneg (Nat.cast_nonneg H) hC]
  have hm : 1 ∈ segmentN N := mem_Icc.mpr ⟨le_rfl,Nat.pos_of_ne_zero hN⟩
  refine (abel he (fun _ _ => damp_nn H T _) (fun _ hi _ _ hij =>
    damp_anti _ _ (mem_Icc.mp hi).1 hij)).trans ?_
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',ite_eq_left hm]
  refine add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hC) ?_
  rw [harmonic,mul_sum]
  refine sum_le_sum fun j _ => ?_
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hA).trans_eq (by ring)

theorem mixed_prefix (H T : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ n ∈ segmentN N, ∑ j ∈ segmentN n, f j ≤ C + A*n + B*Real.sqrt n) :
    ∑ j ∈ segmentN N, damp H T j ^ 2 * f j ≤
      H^2*C + ((H:ℝ)*T*A + H*Real.sqrt (H*(T:ℝ))*B)*harmonic N := by
  have he (n : ℕ) (hn : n ∈ segmentN N) :
      ∑ j ∈ segmentN n, f j ≤ ∑ j ∈ segmentN n,
        ((if j=1 then C else 0)+A+B*(1/Real.sqrt j)) := by
    have hm : 1 ∈ segmentN n := mem_Icc.mpr ⟨le_rfl,(mem_Icc.mp hn).1⟩
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,segment_card,
      sum_ite_eq',ite_eq_left hm,← mul_sum,mul_comm (n:ℝ)]
    exact (h n hn).trans (add_le_add_right (mul_le_mul_of_nonneg_left (sqrt_lower n) hB) _)
  by_cases hN : N=0
  · simp [hN,harmonic,segmentN,mul_nonneg (sq_nonneg _) hC]
  have hm : 1 ∈ segmentN N := mem_Icc.mpr ⟨le_rfl,Nat.pos_of_ne_zero hN⟩
  refine (abel (w := fun j => damp H T j ^ 2) he (fun _ _ => sq_nonneg _)
    (fun _ hi _ _ hij => pow_le_pow_left₀ (damp_nn _ _ _)
      (damp_anti _ _ (mem_Icc.mp hi).1 hij) _)).trans ?_
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',ite_eq_left hm]
  rw [add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (damp_nn _ _ _) (min_le_left _ _) _) hC) ?_
  rw [harmonic,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h₁ := mul_le_mul_of_nonneg_right (damp_sq H T j) hA
  have h₂ := mul_le_mul_of_nonneg_right (damp_root H T j) hB
  linarith only [h₁,h₂]

end BeyondBox.CommonFrequency
