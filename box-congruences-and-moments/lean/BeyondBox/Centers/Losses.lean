module

public import BeyondBox.Centers.Aligned
public import BoxMoments.Pairing.Orient

/-!
# Uniform harmonic and divisor losses up to the sixth power
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

theorem harmonic_power (hε : 0 < ε) (hN : 0 < N) :
    H N ≤ 2*(1+1/ε)*(N:ℝ)^ε := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by positivity
  have he := add_one_le_exp (log (N:ℝ)*ε)
  rw [← rpow_def_of_pos hp] at he
  have hd : log (N:ℝ) ≤ (N:ℝ)^ε/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hh := log_le_log (by positivity : 0 < 1+(N:ℝ)) (by linarith : 1+(N:ℝ) ≤ 2*N)
  rw [log_mul (by norm_num) hp.ne'] at hh
  have ht := one_le_rpow hn hε.le
  have hr := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  apply (H_le N).trans
  rw [mul_assoc,add_mul,one_mul,one_div,inv_mul_eq_div]
  linarith

theorem losses (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N m : ℕ, 0 < N → m ≤ N^6 →
      Loss m N (C*(N:ℝ)^ε) ∧ H N ≤ C*(N:ℝ)^ε := by
  obtain ⟨B,hB,hb⟩ := BoxMoments.Pairing.divisor_subpower (by positivity : 0 < ε/7)
  let C := max B (2*(1+1/ε))
  have hc : 1 ≤ C := hB.trans (le_max_left ..)
  refine ⟨C,hc,fun N m hN hm => ⟨⟨one_le_mul_of_one_le_of_one_le hc
    (one_le_rpow (by exact_mod_cast hN) hε.le),?_⟩,(harmonic_power hε hN).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩⟩
  intro d hd h
  have hj : (d:ℝ) ≤ (N:ℝ)^7 := by
    exact_mod_cast (h.trans ((Nat.mul_le_mul_right _ hm).trans_eq (pow_succ N 6).symm))
  have hp := rpow_le_rpow (Nat.cast_nonneg _) hj (by positivity : 0 ≤ ε/7)
  rw [← rpow_natCast_mul (by positivity),show ((7:ℕ):ℝ)*(ε/7)=ε by norm_num;ring] at hp
  exact (hb d hd).trans (mul_le_mul (le_max_left ..) hp (by positivity) (by positivity))

theorem controlled_losses (hε : 0 < ε) (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N m : ℕ, 0 < N → m ≤ N^6 → ∃ B : ℝ,
      Loss m (D*N) B ∧ H (D*N) ≤ B ∧ B^4 = C*(N:ℝ)^ε := by
  obtain ⟨A,hA,ha⟩ := losses (by positivity : 0 < ε/4)
  refine ⟨(A*(D:ℝ)^(ε/4))^4,one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA
    (one_le_rpow (by exact_mod_cast hD) (by positivity))),fun N m hN hm => ?_⟩
  have hdn : N ≤ D*N := by simpa only [one_mul] using Nat.mul_le_mul_right N (show 1 ≤ D from hD)
  obtain ⟨hu,hb⟩ := ha (D*N) m (by positivity) (hm.trans (Nat.pow_le_pow_left hdn 6))
  refine ⟨_,hu,hb,?_⟩
  rw [Nat.cast_mul,mul_rpow (by positivity) (by positivity),← mul_assoc,mul_pow,
    ← rpow_mul_natCast (by positivity),show ε/4*((4:ℕ):ℝ)=ε by norm_num]

end Centers

end BeyondBox.Pairs
