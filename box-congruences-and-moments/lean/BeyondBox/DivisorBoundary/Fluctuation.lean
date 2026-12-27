module

public import BeyondBox.DivisorBoundary.ErdosKac
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Gaussian divisor-count law and the moving atom threshold
-/

@[expose] public section

noncomputable section

open ArithmeticFunction Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorBoundary

open BeyondBox.DivisorProfile

def normalizer (r : ℕ) (X : ℝ) := entropy r * Real.sqrt (ell X)

def tauZ (r : ℕ) (X : ℝ) (n : ℕ) :=
  (Real.log (n^r).divisors.card - entropy r * ell X) / normalizer r X

theorem normalizer_pos {r : ℕ} (hr : 0 < r) {X : ℝ} (hX : 0 < ell X) :
    0 < normalizer r X := mul_pos (entropy_pos hr) (Real.sqrt_pos.mpr hX)

theorem normalizer_atTop {r : ℕ} (hr : 0 < r) :
    Tendsto (normalizer r) atTop atTop :=
  sqrt_ell_atTop.const_mul_atTop (entropy_pos hr)

theorem tau_prime_diff {r K n : ℕ} (hr : 0 < r) (hn : 0 < n) (hk : SmallSquare K n)
    {X : ℝ} (hX : 0 < ell X) :
    |tauZ r X n - primeZ X n| ≤ (excessBound K : ℝ) / Real.sqrt (ell X) := by
  have hM := entropy_pos hr
  have hS := Real.sqrt_pos.mpr hX
  have ha := log_tau_sandwich hn hr
  have hb : (cardFactors n:ℝ) ≤ cardDistinctFactors n + (excessBound K:ℝ) := by
    exact_mod_cast hk.excess hn
  have hc := ha.2.trans (mul_le_mul_of_nonneg_left hb hM.le)
  unfold tauZ normalizer primeZ
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith [ha.1,
    mul_nonneg hM.le (show (0:ℝ) ≤ excessBound K by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ} {r : ℕ}

theorem tau_gaussian (hu : UniformInteger μ n) (hr : 0 < r) (hEK : ErdosKac) :
    LawLimit μ (fun X ω => tauZ r X (n X ω)) normalCDF := by
  refine law_perturb (omega_law hu hEK) normal_continuous ?_
  intro e he
  have h₀ : Tendsto (fun K : ℕ => (K:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  obtain ⟨K,hK,hK'⟩ := ((eventually_gt_atTop (0:ℕ)).and (h₀.eventually_le_const he)).exists
  have h₂ := (sqrt_ell_atTop.const_div_atTop (excessBound K : ℝ)).eventually_le_const he
  filter_upwards [small_square_risk hu hK, h₂, ell_atTop.eventually (eventually_gt_atTop 0)]
    with X hX heX hpos
  exact (hX.enlarge hK').mono fun _ hw => (tau_prime_diff hr hw.2 hw.1 hpos).trans heX

/-- The critical width, multiplied by a fixed power of log log X. -/
def width (r : ℕ) (A X : ℝ) := scale (entropy r) X * (ell X)^A

def threshold (r : ℕ) (A C X : ℝ) :=
  (Real.log C - A * Real.log (ell X)) / normalizer r X

theorem width_pos (r : ℕ) (A : ℝ) {X : ℝ} (hX : 1 < X) (hL : 0 < ell X) :
    0 < width r A X :=
  mul_pos (scale_pos _ hX) (Real.rpow_pos_of_pos hL _)

theorem atom_iff (hr : 0 < r) {d : ℕ} (hd : 0 < d) {X C : ℝ}
    (hX : 1 < X) (hL : 0 < ell X) (hC : 0 < C) (A : ℝ) :
    width r A X * (d^r).divisors.card < C ↔ tauZ r X d < threshold r A C X := by
  have ht := (Nat.cast_pos (α := ℝ)).mpr (tau_pos r hd)
  have hw := width_pos r A hX hL
  rw [← Real.log_lt_log_iff (mul_pos hw ht) hC, Real.log_mul hw.ne' ht.ne',
    width, Real.log_mul (scale_pos _ hX).ne' (Real.rpow_pos_of_pos hL A).ne',
    scale, Real.log_rpow (Real.log_pos hX), Real.log_rpow hL, tauZ, threshold,
    div_lt_div_iff_of_pos_right (normalizer_pos hr hL)]
  unfold ell
  constructor <;> intro <;> linarith

theorem threshold_zero (hr : 0 < r) (A C : ℝ) :
    Tendsto (threshold r A C) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
    ell_atTop).const_mul (A / entropy r)
  have h' := ((normalizer_atTop hr).const_div_atTop (Real.log C)).sub h
  rw [mul_zero,sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards with X
  simp only [Function.comp_apply, threshold, sub_div, normalizer, Real.sqrt_eq_rpow]
  rw [div_mul_div_comm]

theorem small_mass_probability (hu : UniformInteger μ n) (hr : 0 < r)
    (hEK : ErdosKac) (A : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun X => μ.real {ω | width r A X * ((n X ω)^r).divisors.card < C}) atTop
      (𝓝 (1/2)) := by
  rw [← normal_zero]
  refine (law_moving (tau_gaussian hu hr hEK) normal_continuous (threshold_zero hr A C)).congr' ?_
  filter_upwards [hu, eventually_gt_atTop (1:ℝ),
    ell_atTop.eventually (eventually_gt_atTop 0)] with X hX hx hL
  apply measureReal_congr
  filter_upwards [hX.2.1] with ω hω
  exact (atom_iff hr (mem_Icc.mp hω).1 hx hL hC A).symm


end BeyondBox.DivisorBoundary
