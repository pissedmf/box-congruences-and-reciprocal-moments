module

public import BeyondBox.DivisorProfile.Base

/-!
# Fourier bands and low frequency cutoffs
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical

namespace BeyondBox.DivisorProfile

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

@[fun_prop] theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

theorem phase_add (t s : ℝ) : phase (t+s) = phase t * phase s := by
  unfold phase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

theorem norm_divFT_le (r : ℕ) (X : ℝ) (n : ℕ) (t : ℝ) : ‖divFT r X n t‖ ≤ 1 := by
  rw [divFT, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
  simp only [norm_phase, sum_const, nsmul_eq_mul, mul_one]
  rcases eq_or_ne (↑(n^r).divisors.card : ℝ) 0 with h|h
  · simp [h]
  · exact (inv_mul_cancel₀ h).le

@[fun_prop] theorem continuous_divFT (r : ℕ) (X : ℝ) (n : ℕ) : Continuous (divFT r X n) := by
  unfold divFT
  fun_prop

def lowSet (k : ℕ) := Set.Icc (-(2:ℝ)^k) (2^k)

def cut (k : ℕ) (F : ℝ → ℂ) (x : ℝ) := ∫ t in lowSet k, F t * phase (t*x)

theorem mem_lowSet (k : ℕ) {t : ℝ} : t ∈ lowSet k ↔ |t| ≤ 2 ^ k := abs_le.symm

theorem bandSet_sub (k : ℕ) : bandSet k ⊆ lowSet (k+1) :=
  fun _ ht => (mem_lowSet _).2 ht.2

theorem bandSet_meas (k : ℕ) : MeasurableSet (bandSet k) :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

theorem lowSet_volume (k : ℕ) : volume.real (lowSet k) = 2 * 2 ^ k := by
  rw [lowSet, Real.volume_real_Icc, max_eq_left (by linarith [show 0 < (2 : ℝ) ^ k by positivity])]
  ring

theorem band_bdd (k : ℕ) (F : ℝ → ℂ) :
    BddAbove (Set.range fun x => ‖band k F x‖) := by
  refine ⟨∫ t in bandSet k, ‖F t‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine (norm_integral_le_integral_norm (μ := volume.restrict (bandSet k))
    (fun t => F t * phase (t*x))).trans ?_
  simp only [norm_mul, norm_phase, mul_one, le_refl]

theorem bandNorm_nonneg (k : ℕ) (F : ℝ → ℂ) : 0 ≤ bandNorm k F :=
  (norm_nonneg _).trans (le_ciSup (band_bdd k F) 0)

theorem norm_band_le_bandNorm (k : ℕ) {F : ℝ → ℂ} (_hF : Continuous F) (x : ℝ) :
    ‖band k F x‖ ≤ bandNorm k F := le_ciSup (band_bdd k F) x

theorem norm_freq_sub_le (k : ℕ) {s : Set ℝ} (hs : s ⊆ lowSet k) {F G : ℝ → ℂ}
    (hF : Continuous F) (hG : Continuous G) {d : ℝ}
    (hd : ∀ t, |t| ≤ 2^k → ‖F t - G t‖ ≤ d) (x : ℝ) :
    ‖(∫ t in s, F t * phase (t*x)) - ∫ t in s, G t * phase (t*x)‖ ≤ 2 * 2 ^ k * d := by
  have h0 : 0 ≤ d := (norm_nonneg _).trans (hd 0 (by simp))
  have hp (H : ℝ → ℂ) (hH : Continuous H) :
      IntegrableOn (fun t => H t * phase (t*x)) s :=
    ((show Continuous fun t => H t * phase (t*x) by fun_prop).integrableOn_Icc).mono_set hs
  rw [← integral_sub (hp _ hF) (hp _ hG), mul_comm _ d]
  have hfin : volume (lowSet k) < ⊤ := isCompact_Icc.measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const ((measure_mono hs).trans_lt hfin)
    (C := d) ?_).trans (mul_le_mul_of_nonneg_left ?_ h0)
  · intro t ht
    rw [← sub_mul, norm_mul, norm_phase, mul_one]
    exact hd _ ((mem_lowSet _).1 (hs ht))
  · exact (measureReal_mono hs hfin.ne).trans (lowSet_volume k).le

theorem norm_band_sub_le (k : ℕ) {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G)
    {d : ℝ} (hd : ∀ t, |t| ≤ 2^(k+1) → ‖F t - G t‖ ≤ d) (x : ℝ) :
    ‖band k F x - band k G x‖ ≤ 2 * 2 ^ (k+1) * d :=
  norm_freq_sub_le _ (bandSet_sub k) hF hG hd x

theorem norm_cut_sub_le (k : ℕ) {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G)
    {d : ℝ} (hd : ∀ t, |t| ≤ 2^k → ‖F t - G t‖ ≤ d) (x : ℝ) :
    ‖cut k F x - cut k G x‖ ≤ 2 * 2 ^ k * d :=
  norm_freq_sub_le _ (Set.Subset.refl _) hF hG hd x

theorem continuous_cut (k : ℕ) {F : ℝ → ℂ} (hF : Continuous F) : Continuous (cut k F) := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry
  fun_prop

end BeyondBox.DivisorProfile
