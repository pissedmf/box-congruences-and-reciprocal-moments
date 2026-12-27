module

public import BeyondBox.DigitPath.Marks
public import BeyondBox.DigitPath.Budget
public import BeyondBox.DigitPath.Tail

/-!
# An effective charge bound independent of the unknown exceptional threshold
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


theorem charge32 (bad : Bad) (q : ℕ) (hq : 0 < q) :
    (law32.Cost (test32 bad q):ℝ) ≤ 5000 * (q:ℝ)^(-1-(0.01:ℝ)) := by
  have hh := density32.risk exponent32_pos exponent32_upper (by norm_num)
    (test32 bad q) (marks bad q) (fun i => (centre q i:ℝ))
    (r:=3/(q:ℝ)^2) (by positivity) (cover32 bad q hq)
  have hm := marks_bound bad q
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hr : (3 / (q:ℝ)^2)^exponent32 ≤ 3 * (q:ℝ)^(-(2*exponent32)) := by
    rw [Real.div_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,Real.rpow_neg (by positivity),
      ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      exponent32_upper).trans (Real.rpow_one _).le
  calc
    _ ≤ 66*(q:ℝ)^(0.81:ℝ) * (4*6*(3*(q:ℝ)^(-(2*exponent32)))) :=
      hh.trans (mul_le_mul hm (mul_le_mul_of_nonneg_left hr (by norm_num))
        (by positivity) (by positivity))
    _ = 4752 * ((q:ℝ)^(0.81:ℝ) * (q:ℝ)^(-(2*exponent32))) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add (by positivity)]
      exact mul_le_mul (by norm_num)
        (Real.rpow_le_rpow_of_exponent_le hp (by linarith [exponent32_lower]))
        (by positivity) (by norm_num)

/-- A large but explicit precision cutoff. Evaluating any one digit needs finite arithmetic. -/
def cutoff32 (n : ℕ) : ℕ := (500000*2^n)^100

def trunc32 (n : ℕ) := range (cutoff32 n + 1)

theorem tail32 (bad : Bad) : law32.Tail (test32 bad) trunc32 := by
  intro n F hF
  have hQ : 0 < cutoff32 n := by unfold cutoff32; positivity
  have hf : ∀ q ∈ F, cutoff32 n < q := by
    intro q hq
    by_contra! hu
    exact disjoint_left.mp hF hq (mem_range.mpr (by omega))
  calc
    _ ≤ ∑ q ∈ F, 5000 * (q:ℝ)^(-1-(0.01:ℝ)) :=
      sum_le_sum fun q hq => charge32 bad q (hQ.trans (hf _ hq))
    _ ≤ 5000 * ((cutoff32 n:ℝ)^(-(0.01:ℝ)) / 0.01) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_sum _ hQ _ (by norm_num) F hf) (by norm_num)
    _ = _ := by
      rw [cutoff32]
      push_cast
      rw [← Real.rpow_natCast_mul (by positivity),
        show ((100:ℕ):ℝ)*(-(0.01:ℝ)) = -1 by norm_num,Real.rpow_neg_one,div_pow,one_pow]
      field_simp
      ring

end BeyondBox.DigitPath
