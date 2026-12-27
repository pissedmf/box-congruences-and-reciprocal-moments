module

public import BeyondBox.RandomOscillation.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Passage from block counts to arbitrary real frequencies
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Classical

namespace BeyondBox.RandomOscillation

namespace Rates

variable {m J : ℕ} {p h b ρ M Δ χ R : ℝ} (r : Rates m p h b ρ M Δ χ)

def B : ℝ := r.a * (r.l+1 : ℝ)

lemma B_pos : 0 < r.B := mul_pos r.a_pos (by positivity)

def blocks (R : ℝ) : ℕ := ⌊log R / r.B⌋₊

def cutoff (j : Fin J) : ℝ := exp (r.B * j.val)

lemma blocks_tendsto : Tendsto r.blocks atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (n*r.B))] with R hR
  exact Nat.le_floor ((le_div_iff₀ r.B_pos).mpr hR)

lemma blocks_lower (hR : 1 ≤ R) : r.B * r.blocks R ≤ log R :=
  (le_div_iff₀' r.B_pos).mp (Nat.floor_le (div_nonneg (log_nonneg hR) r.B_pos.le))

lemma blocks_upper (R : ℝ) : log R < r.B * (r.blocks R + 1 : ℝ) :=
  (div_lt_iff₀' r.B_pos).mp (Nat.lt_floor_add_one _)

lemma radius_upper (hR : 0 < R) : R ≤ exp (r.B * (r.blocks R + 1 : ℝ)) :=
  (log_le_iff_le_exp hR).mp (r.blocks_upper R).le

lemma cutoff_bound (hR : 1 ≤ R) (j : Fin (r.blocks R)) :
    r.cutoff j ≤ Δ * R / 4 := by
  have hj : (j.val : ℝ) + 1 ≤ r.blocks R := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hlt := (mul_le_mul_of_nonneg_left hj r.B_pos.le).trans (r.blocks_lower hR)
  have hr : 0 < R := zero_lt_one.trans_le hR
  calc
    _ ≤ exp (-r.B + log R) := exp_le_exp.mpr (by linarith)
    _ = exp (-r.B) * R := by rw [exp_add, exp_log hr]
    _ ≤ (Δ/4) * R := mul_le_mul_of_nonneg_right r.digit_gap hr.le
    _ = _ := by ring

lemma volume_absorption {C Q K v : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hv : v ≤ K * exp (r.a*Q)) :
    v * r.envelope C J Q ^ p ≤
      K * exp ((1 + m*log C - (12*r.a+4)*r.N J)*p) := by
  unfold envelope
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
  rw [← Real.exp_mul, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hK
  linarith only [mul_le_mul_of_nonneg_right r.gap.le hQ]

/-- The polynomial number of profiles costs less than the remaining
exponential slack. This estimate is uniform in the real radius `R`. -/
lemma eventually_total (C K : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      (K * (1 + (r.blocks R : ℝ))^m) *
        (K * exp ((1 + m*log C - (12*r.a+4)*r.N (r.blocks R))*p)) ≤ R^(-12*p) := by
  let D := K*K*exp ((1 + m*log C + 12*r.B)*p)
  have ht : Tendsto (fun R : ℝ => 1+(r.blocks R : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_natCast_atTop_atTop.comp r.blocks_tendsto)
  filter_upwards [((tendsto_exp_div_pow_atTop m).comp ht).eventually
    (eventually_ge_atTop D), r.blocks_tendsto.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℝ)] with R hD h1 hR
  let j := r.blocks R
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hd : D * (1 + (j : ℝ))^m ≤ exp (1+j : ℝ) :=
    (le_div_iff₀ (by positivity)).mp hD
  have hn : 1 + (j : ℝ) ≤ 4 * r.N j * p := by
    have hJ := r.J_le_N j
    have hp := mul_le_mul_of_nonneg_left r.p_one (r.N_nonneg j)
    linarith
  have hu : log R ≤ r.a*r.N j + r.B := by
    have hR' : log R < r.B * (j+1 : ℝ) := r.blocks_upper _
    unfold N B at *
    linarith
  let e := - (12 * (r.a * r.N j + r.B) + 4 * r.N j) * p
  calc
    _ = D * (1 + (j : ℝ))^m * exp e := by
      change (K * (1 + (j : ℝ))^m) *
        (K * exp ((1 + m*log C - (12*r.a+4)*r.N j)*p)) = _
      have he : (1 + m*log C - (12*r.a+4)*r.N j)*p =
          (1 + m*log C + 12*r.B)*p + e := by unfold e; ring
      rw [he, exp_add]
      unfold D
      ring
    _ ≤ exp (1+j : ℝ) * exp e := mul_le_mul_of_nonneg_right hd (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, rpow_def_of_pos hR, exp_le_exp]
      unfold e
      linarith only [hn, mul_le_mul_of_nonneg_right hu (zero_le_one.trans r.p_one)]

end Rates

end BeyondBox.RandomOscillation
