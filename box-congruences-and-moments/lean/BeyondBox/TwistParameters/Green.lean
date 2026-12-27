module

public import BeyondBox.TwistParameters.Potential

/-!
# A uniform Hölder exponent for local Green functions
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Green

/-- A common exponent can be chosen after taking the largest Lipschitz
constant over the finitely many places and coordinate maps. -/
lemma exponent {a : ℝ} (ha : 1 ≤ a) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ a^θ < 4 := by
  have h0 := Real.log_nonneg ha
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  let θ := min 1 (Real.log 2 / (Real.log a + 1))
  have ht : 0 < θ := by unfold θ; positivity
  refine ⟨θ, ht, min_le_left _ _, ?_⟩
  have hu := (le_div_iff₀ (show 0 < Real.log a + 1 by positivity)).mp
    (show θ ≤ Real.log 2 / (Real.log a + 1) from min_le_right _ _)
  have he : Real.log a * θ ≤ Real.log 2 := by linarith
  rw [Real.rpow_def_of_pos (by linarith : 0 < a)]
  exact (Real.exp_le_exp.mpr he).trans_lt (by rw [Real.exp_log (by norm_num)]; norm_num)

private lemma interpolate {C a d θ x : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (ht : 0 < θ) (hu : θ ≤ 1)
    (h : |x| ≤ C) (h' : |x| ≤ C * (a*d)) :
    |x| ≤ C * (a ^ θ * d ^ θ) := by
  rw [← Real.mul_rpow ha hd]
  rcases le_total 1 (a*d) with h₁ | h₁
  · exact h.trans (le_mul_of_one_le_right hC (Real.one_le_rpow h₁ ht.le))
  · refine h'.trans (mul_le_mul_of_nonneg_left ?_ hC)
    simpa using Real.rpow_le_rpow_of_exponent_ge' (mul_nonneg ha hd) h₁ ht.le hu

/-- An iterate with Lipschitz growth a^k costs only (a^θ)^k after using
the oscillation bound. The duplication denominator then dominates. -/
theorem holder {C a d θ x y : ℝ} {u v : ℕ → ℝ}
    (hC : 0 ≤ C) (hd : 0 ≤ d) (ha : 1 ≤ a)
    (ht : 0 < θ) (hu : θ ≤ 1) (hq : a ^ θ < 4)
    (hi : |x - y| ≤ C) (hi' : |x - y| ≤ C*d)
    (hb : ∀ k, |u k| ≤ C) (hb' : ∀ k, |v k| ≤ C)
    (hg : ∀ k, |u k - v k| ≤ C)
    (hl : ∀ k, |u k - v k| ≤ C * (a^k*d)) :
    |potential x u - potential y v| ≤
      (C + (C/4) * (1-a^θ/4)⁻¹) * d^θ := by
  have ha0 := zero_le_one.trans ha
  have h0 : |x-y| ≤ C * d ^ θ := by
    simpa using interpolate hC hd zero_le_one ht hu hi (by simpa using hi')
  have hq0 : 0 ≤ a^θ/4 := by positivity
  have hq1 : a^θ/4 < 1 := by linarith
  have hm := (summable_geometric_of_lt_one hq0 hq1).mul_left (C/4 * d^θ)
  have hle (k : ℕ) :
      ‖((1:ℝ)/4)^(k+1) * u k - ((1:ℝ)/4)^(k+1) * v k‖ ≤ C/4 * d^θ * (a^θ/4)^k := by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg
      (by positivity : 0 ≤ ((1:ℝ)/4)^(k+1))]
    refine (mul_le_mul_of_nonneg_left
      (interpolate hC hd (pow_nonneg ha0 k) ht hu (hg k) (hl k))
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast_mul ha0, mul_comm (k : ℝ), Real.rpow_mul_natCast ha0,
      pow_succ, div_pow, div_pow, one_pow]
    ring
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hm
  have hsum := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hm)
  rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at hsum
  unfold potential
  rw [add_sub_add_comm, ← (summable hb).tsum_sub (summable hb')]
  refine (abs_add_le _ _).trans ((add_le_add h0 hsum).trans_eq ?_)
  ring

/-- Iteration of a Lipschitz map on the chordal line supplies the required
growth bound on the defect. -/
lemma iterate {Y : Type*} [PseudoMetricSpace Y] {F : Y → Y} {ℓ : Y → ℝ}
    {a C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hf : ∀ x y, dist (F x) (F y) ≤ a * dist x y)
    (hg : ∀ x y, |ℓ x - ℓ y| ≤ C * dist x y) (x y : Y) (k : ℕ) :
    |ℓ (F^[k] x) - ℓ (F^[k] y)| ≤ C * (a^k * dist x y) := by
  apply (hg _ _).trans
  apply mul_le_mul_of_nonneg_left _ hc
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hf _ _).trans (mul_le_mul_of_nonneg_left ih ha)

end Green

end BeyondBox.TwistParameters
