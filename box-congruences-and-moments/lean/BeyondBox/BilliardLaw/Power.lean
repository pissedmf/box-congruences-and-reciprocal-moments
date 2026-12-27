module

public import BeyondBox.BilliardLaw.Condensation

/-!
# Logarithmic gauges and a second condensation
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

def logGauge (p : ℝ) (n : ℕ) : ℝ :=
  (log (log n)) ^ (2 - p) / (log n) ^ (1 - 2*c)

theorem exponent_pos : 0 < 1 - 2*c := by linarith [c_lt]

private theorem double_log_test {p : ℝ} (hp : 0 ≤ p) :
    Summable (fine (fun _ => 1) 1 (1+p)) ↔ 0 < p := by
  have h : Gauge (fun _ => 1) :=
    ⟨fun _ _ => zero_lt_one,fun _ _ => le_rfl⟩
  have h₁ := logarithmic_condensation h (by norm_num : (0 : ℝ) ≤ 1)
    (show 0 ≤ 1+p by linarith)
  have h₂ := logarithmic_condensation h (show 0 ≤ 1+p by linarith) (le_refl (0 : ℝ))
  have he : coarse (fun _ => 1) 1 (1+p) = fine (fun _ => 1) (1+p) 0 := by
    funext i
    simp only [coarse,fine,rpow_one,rpow_zero,mul_one]
  rw [h₁, he, h₂]
  unfold coarse
  simpa only [rpow_zero, mul_one, lt_add_iff_pos_right] using
    (Real.summable_one_div_nat_rpow (p := 1+p))

theorem logGauge_pos {p : ℝ} {n : ℕ} (hn : 1 < log n) : 0 < logGauge p n := by
  have h₁ := log_pos hn
  have h₂ : 0 < log n := by linarith
  unfold logGauge
  positivity

private theorem slope_log {x y p a : ℝ} (hx : 0 < x) (h : x ≤ y)
    (ha : p ≤ a * x) (hp : 0 ≤ p) :
    p * (log y - log x) ≤ a * (y - x) := by
  have hy := hx.trans_le h
  rw [← log_div hy.ne' hx.ne']
  have h₁ := log_le_sub_one_of_pos (div_pos hy hx)
  have h₂ := sub_nonneg.mpr ((one_le_div hx).mpr h)
  refine (mul_le_mul_of_nonneg_left h₁ hp).trans
    ((mul_le_mul_of_nonneg_right ha h₂).trans ?_)
  exact le_of_eq (by field_simp)

theorem logGauge_anti {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {m n : ℕ} (hm : 1 < log m) (hm' : 2 ≤ (1 - 2*c) * log (log m)) (hmn : m ≤ n) :
    logGauge p n ≤ logGauge p m := by
  have h₀ : 0 < (m : ℝ) := by
    have hm₀ : m ≠ 0 := by rintro rfl; norm_num at hm
    positivity
  have h₁ : 0 < log m := by linarith
  have h₂ := log_le_log h₀ (Nat.cast_le.mpr hmn)
  have h₃ := h₁.trans_le h₂
  have h₄ := log_pos hm
  have h₅ := log_le_log h₁ h₂
  have h₆ := h₄.trans_le h₅
  have hs := slope_log h₄ h₅ (show 2-p ≤ (1 - 2*c) * log (log m) by linarith)
    (by linarith)
  rw [← log_le_log_iff (logGauge_pos (hm.trans_le h₂)) (logGauge_pos hm),
    logGauge, logGauge, log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_rpow h₆, log_rpow h₃, log_rpow h₄, log_rpow h₁]
  linarith

theorem logGauge_fine {p : ℝ} {n : ℕ} (hn : 1 < log n) :
    fine (logGauge p) (2*c) 3 n = fine (fun _ => 1) 1 (1+p) n := by
  have h := log_pos hn
  have h' : 0 < log n := by linarith
  have h₀ : 0 < (n : ℝ) := by
    have hn₀ : n ≠ 0 := by rintro rfl; norm_num at hn
    positivity
  unfold fine logGauge
  rw [rpow_one]
  have ha : (log n) ^ (1 - 2*c) * (log n) ^ (2*c) = log n := by
    rw [← rpow_add h',sub_add_cancel,rpow_one]
  have hb : (log (log n)) ^ (2-p) * (log (log n)) ^ (1+p) = (log (log n)) ^ (3 : ℝ) := by
    rw [← rpow_add h,show 2-p+(1+p) = 3 by ring]
  rw [← hb]
  field_simp
  exact ha.symm

theorem logGauge_extend {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ ψ : ℕ → ℝ, Gauge ψ ∧ (ψ =ᶠ[atTop] logGauge p) ∧
      (Summable (dyadicTerm ψ) ↔ 0 < p) := by
  have ha := exponent_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp <| (nat_log_tendsto.eventually_gt_atTop 1).and
    (nat_loglog_tendsto.eventually_ge_atTop (2 / (1 - 2*c)))
  let ψ := fun n => logGauge p (max N n)
  have hψ : Gauge ψ := by
    constructor
    · intro n _
      exact logGauge_pos (hN _ (le_max_left _ _)).1
    · intro m n _ hmn
      obtain ⟨hm,hm'⟩ := hN (max N m) (le_max_left _ _)
      exact logGauge_anti hp hp' hm (by rw [div_le_iff₀ ha] at hm'; linarith)
        (max_le_max le_rfl hmn)
  have he : ψ =ᶠ[atTop] logGauge p :=
    (eventually_ge_atTop N).mono fun n hn => by simp only [ψ, max_eq_right hn]
  refine ⟨ψ,hψ,he,?_⟩
  have hcond : Summable (fine ψ (2*c) 3) ↔ Summable (dyadicTerm ψ) := by
    rw [logarithmic_condensation hψ (by linarith [c_pos]) (by norm_num)]
    refine summable_congr_atTop ?_
    filter_upwards [eventually_ge_atTop 2] with i hi
    rw [dyadicTerm_eq hi, seriesTerm, coarse]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [← hcond, ← double_log_test hp]
  refine summable_congr_atTop ?_
  filter_upwards [he, nat_log_tendsto.eventually_gt_atTop 1] with n he' hn
  exact (show fine ψ (2*c) 3 n = fine (logGauge p) (2*c) 3 n by unfold fine; rw [he']).trans
    (logGauge_fine hn)

end BeyondBox.BilliardLaw
