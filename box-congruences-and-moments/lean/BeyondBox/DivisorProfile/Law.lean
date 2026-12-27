module

public import BeyondBox.DivisorProfile.Reconstruct
public import BeyondBox.DivisorPoisson.Phase

/-!
# Bounds uniform in spatial translations
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology Finset
open scoped Classical

namespace BeyondBox.DivisorProfile

section

def cutSlope (k : ℕ) := 2 * Real.pi * (2 : ℝ)^k * (2 * 2^k)

theorem cutSlope_nonneg (k : ℕ) : 0 ≤ cutSlope k := by
  unfold cutSlope
  positivity

theorem norm_cut_le (k : ℕ) {F : ℝ → ℂ} (h : ∀ t, ‖F t‖ ≤ 1) (x : ℝ) :
    ‖cut k F x‖ ≤ 2 * 2^k := by
  have ht : volume (lowSet k) < ⊤ := isCompact_Icc.measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const ht (C := 1) ?_).trans ?_
  · intro t _
    rw [norm_mul, norm_phase, mul_one]
    exact h t
  · rw [lowSet_volume, one_mul]

theorem cut_lipschitz (k : ℕ) {F : ℝ → ℂ} (hF : Continuous F)
    (h : ∀ t, ‖F t‖ ≤ 1) (x y : ℝ) :
    ‖cut k F x - cut k F y‖ ≤ cutSlope k * |x-y| := by
  have ht : volume (lowSet k) < ⊤ := isCompact_Icc.measure_lt_top
  have hi (z : ℝ) : IntegrableOn (fun t => F t * phase (t*z)) (lowSet k) :=
    (show Continuous fun t => F t * phase (t*z) by fun_prop).integrableOn_Icc
  unfold cut
  rw [← integral_sub (hi x) (hi y)]
  refine (norm_setIntegral_le_of_norm_le_const ht (C := 2 * Real.pi * (2^k * |x-y|))
    ?_).trans ?_
  · intro t htk
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (h t)).trans ?_
    refine (DivisorPoisson.norm_phase_sub_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    gcongr
    exact (mem_lowSet k).mp htk
  · rw [lowSet_volume, cutSlope]
    exact le_of_eq (by ring)

theorem re_sub_le (z w : ℂ) : |z.re - w.re| ≤ ‖z - w‖ := by
  rw [← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem Good.profile_le {k : ℕ} {ε : ℝ} {F : ℝ → ℂ} (hg : Good k ε F)
    (hF : Continuous F) (h : ∀ t, ‖F t‖ ≤ 1) (x : ℝ) :
    |profile F x| ≤ ε + 2 * 2^k :=
  (Complex.abs_re_le_norm _).trans ((norm_le_norm_sub_add _ (cut k F x)).trans
    (add_le_add (hg.close hF x) (norm_cut_le k h x)))

theorem Good.profile_modulus {k : ℕ} {ε : ℝ} {F : ℝ → ℂ} (hg : Good k ε F)
    (hF : Continuous F) (h : ∀ t, ‖F t‖ ≤ 1) (x y : ℝ) :
    |profile F x - profile F y| ≤ 2 * ε + cutSlope k * |x-y| := by
  refine (re_sub_le _ _).trans ?_
  have h₁ := dist_triangle (reconstruct F x) (cut k F x) (reconstruct F y)
  have h₂ := dist_triangle (cut k F x) (cut k F y) (reconstruct F y)
  simp only [dist_eq_norm] at h₁ h₂
  rw [norm_sub_rev (cut k F y)] at h₂
  linarith [hg.close hF x, hg.close hF y, cut_lipschitz k hF h x y]

end

/-! ## Probability measures of normalized logarithms -/

section

def transform (ν : Measure ℝ) (t : ℝ) := ∫ y, phase (-t*y) ∂ν

theorem norm_transform_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    ‖transform ν t‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · exact Eventually.of_forall fun x => (norm_phase _).le
  · rw [probReal_univ, mul_one]

@[fun_prop] theorem continuous_transform (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Continuous (transform ν) := by
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro x
    exact (show Continuous fun y => phase (-x*y) by fun_prop).aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => (norm_phase _).le
  · exact integrable_const _
  · exact Eventually.of_forall fun _ => by fun_prop

def divisorMeasure (r : ℕ) (X : ℝ) (n : ℕ) : Measure ℝ :=
  (↑(n^r).divisors.card : ENNReal)⁻¹ •
    ∑ d ∈ (n^r).divisors, Measure.dirac (divPos r X n d)

def countDiv (r : ℕ) (X : ℝ) (n : ℕ) (s : Set ℝ) : ℕ :=
  #{d ∈ (n^r).divisors | divPos r X n d ∈ s}

theorem tau_pos (r : ℕ) {n : ℕ} (hn : 0 < n) : 0 < (n^r).divisors.card :=
  card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩

theorem divisorMeasure_apply (r : ℕ) (X : ℝ) (n : ℕ) (s : Set ℝ) :
    divisorMeasure r X n s = (↑(n^r).divisors.card : ENNReal)⁻¹ * countDiv r X n s := by
  rw [divisorMeasure, smul_apply, smul_eq_mul, sum_apply]
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, sum_boole, countDiv]

theorem divisorMeasure_prob (r : ℕ) (X : ℝ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (divisorMeasure r X n) := by
  constructor
  rw [divisorMeasure_apply]
  have he : countDiv r X n Set.univ = (n^r).divisors.card := by simp [countDiv]
  rw [he]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (tau_pos r hn).ne') (by finiteness)

theorem divisorMeasure_real (r : ℕ) (X : ℝ) (n : ℕ) {s : Set ℝ} (_hs : MeasurableSet s) :
    (divisorMeasure r X n).real s = (countDiv r X n s : ℝ) / (n^r).divisors.card := by
  rw [measureReal_def, divisorMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, mul_comm, div_eq_mul_inv]

theorem transform_divisorMeasure (r : ℕ) (X : ℝ) (n : ℕ) :
    transform (divisorMeasure r X n) = divFT r X n := by
  funext t
  rw [transform, divisorMeasure, integral_smul_measure, integral_finsetSum_measure]
  · simp only [divFT, integral_dirac, Complex.real_smul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
  · intro i _
    exact integrable_dirac (by finiteness)

end

end BeyondBox.DivisorProfile
