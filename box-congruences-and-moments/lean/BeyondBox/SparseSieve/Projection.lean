module

public import BeyondBox.SparseSieve.End

/-!
# Signed projection and uniform disappearance of each proper conductor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open MultiplierMoment

variable {L T : ℝ} {q M N K : ℕ} {a σ : ℤ}

theorem lift_cost {b : ℕ} (h : Cost b T) {S : ℝ} (hu : T ≤ S) : Cost b S :=
  ⟨h.one.trans hu,fun n hn => (h.tau n hn).trans hu,fun n hn => (h.harm n hn).trans hu⟩

theorem project_grid (h : Sizes L M N q K)
    (hT : Cost ⌊mag L 60⌋₊ (mag L 0.02)) (ha : IsCoprime a (q:ℤ))
    (hσ : σ = 1 ∨ σ = -1) :
    (σ:ℝ) * E q a M N K - 392/mag L 2 ≤ (σ:ℝ) * P q a M N K := by
  have hK := Nat.cast_pos.mp ((mag_pos _ _).trans_le h.cut)
  have hq := zero_lt_one.trans h.modulus
  have hf : M*N ≤ ⌊mag L 60⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    refine le_trans (mul_le_mul h.leftUpper h.rightUpper (by positivity) (mag_pos _ _).le) ?_
    rw [mag_mul]
    exact mag_mono h.large.le (by norm_num)
  have ht := hT.mono hf
  have hp := mag_pos L 2
  have hz := mag_pos L 7.48
  have he : 8 * mag L 0.02 ^ 4 / mag L 7.48 ≤ 8/mag L 2 := by
    rw [div_le_div_iff₀ hz hp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mag_pow,mag_mul]
    exact mag_mono h.large.le (by norm_num)
  have hm (f : ℕ) (hf : f ∈ q.divisors) (hne : f ≠ q) := end_saving h hT ha hf hne
  have hs := separation ht h.modulus h.volume hK ha hz h.rough
  have hu := SignedTest.mob_lower hq hσ (by positivity) h.divisors hm hs
    (le_refl ((σ:ℝ) * E q a M N K))
  simp only [div_eq_mul_inv] at he hu ⊢
  linarith only [he,hu]

end BeyondBox.SparseSieve
