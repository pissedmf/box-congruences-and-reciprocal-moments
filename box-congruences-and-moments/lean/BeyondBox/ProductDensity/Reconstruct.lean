module

public import BeyondBox.ProductDensity.Tests
public import BeyondBox.ProductDensity.Interpolation
public import BeyondBox.ProductDensity.Paths
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Locally uniform reconstruction and the endpoint modulus
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Finset Set
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ}

def piece (μ : Measure ℝ) : ℕ → ℝ → ℂ
  | 0 => low μ
  | n+1 => band μ n

def reconstruct (μ : Measure ℝ) (x : ℝ) : ℂ := ∑' i, piece μ i x

theorem truncated_sum (n : ℕ) (x : ℝ) :
    truncated μ n x = ∑ i ∈ range (n + 1), piece μ i x := by
  induction n with
  | zero => simp [truncated, cut, piece, low]
  | succ n ih =>
    rw [truncated_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rfl

theorem norm_piece (i : ℕ) (x : ℝ) : ‖piece μ i x‖ ≤ 4 * 2 ^ i := by
  cases i with
  | zero =>
    unfold piece low
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) isCompact_Icc.measure_lt_top
      (fun t _ ↦ ?_)).trans ?_
    · rw [norm_mul, norm_wave, one_mul]
      exact norm_hat_le _ _
    · norm_num [Real.volume_real_Icc_of_le]
  | succ n =>
    refine (norm_band_le μ n x).trans ?_
    rw [pow_succ]
    linarith [show 0 < (2:ℝ)^n by positivity]

theorem piece_lipschitz (i : ℕ) (x y : ℝ) :
    ‖piece μ i x - piece μ i y‖ ≤ 16 * Real.pi * 4 ^ i * |x-y| := by
  cases i with
  | zero => simpa only [piece, pow_zero, mul_one] using norm_low_sub_le μ x y
  | succ n =>
    refine (norm_band_sub_le (μ := μ) (ν := μ) (D := 0) le_rfl (by simp) n x y).trans ?_
    rw [pow_succ]
    linarith [show 0 ≤ Real.pi * |x-y| * 4 ^ n by positivity]

@[fun_prop] theorem continuous_piece (i : ℕ) : Continuous (piece μ i) := by
  refine LipschitzWith.continuous (K := ⟨16 * Real.pi * 4 ^ i, by positivity⟩)
    (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  rw [dist_eq_norm, Real.dist_eq]
  exact piece_lipschitz i x y

theorem Decay.pieces (hm : 0 < m) (h : Decay m (band μ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (x : ℝ), |x| ≤ A → ‖piece μ i x‖ ≤ C * ratio m ^ i := by
  obtain ⟨K, hK, hK'⟩ := h A
  obtain ⟨N, hN⟩ := eventually_atTop.mp hK'
  have hq := ratio_pos m
  refine ⟨max ((4 * 2 ^ N) / ratio m ^ N) (K / ratio m), by positivity, ?_⟩
  intro i x hx
  by_cases hi : i ≤ N
  · have hq' := pow_le_pow_of_le_one hq.le (ratio_lt_one hm).le hi
    calc
      _ ≤ 4 * 2 ^ i := norm_piece _ _
      _ ≤ 4 * 2 ^ N := by gcongr; norm_num
      _ = (4 * 2 ^ N / ratio m ^ N) * ratio m ^ N :=
        (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul (le_max_left _ _) hq' (by positivity) (by positivity)
  · cases i with
    | zero => omega
    | succ n =>
      refine (hN n (by omega) x hx).trans ?_
      rw [pow_succ, mul_comm (ratio m ^ n), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp (le_max_right _ _)) (by positivity)

theorem Decay.summable (hm : 0 < m) (h : Decay m (band μ)) (x : ℝ) :
    Summable fun i ↦ piece μ i x := by
  obtain ⟨A,hA⟩ := exists_nat_gt |x|
  obtain ⟨C,_,hC⟩ := h.pieces hm A
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (ratio_pos _).le (ratio_lt_one hm)).mul_left C)
    (fun i ↦ hC i x hA.le)

theorem Decay.limit (hm : 0 < m) (h : Decay m (band μ)) (x : ℝ) :
    Tendsto (fun n ↦ truncated μ n x) atTop (𝓝 (reconstruct μ x)) := by
  simp_rw [truncated_sum]
  exact (h.summable hm x).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem Decay.continuous (hm : 0 < m) (h : Decay m (band μ)) :
    Continuous (reconstruct μ) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨A,hA⟩ := exists_nat_gt |x|
  obtain ⟨C,_,hC⟩ := h.pieces hm A
  have hu := continuousOn_tsum (s := {y : ℝ | |y| ≤ A}) (f := piece μ)
    (fun i ↦ (continuous_piece i).continuousOn)
    ((summable_geometric_of_lt_one (ratio_pos _).le (ratio_lt_one hm)).mul_left C) hC
  exact hu.continuousAt (continuous_abs.continuousAt (ge_mem_nhds hA))

theorem Decay.local_holder (hm : 0 < m) (h : Decay m (band μ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      |(reconstruct μ x).re - (reconstruct μ y).re| ≤ C * |x-y| ^ exponent m := by
  obtain ⟨C,hC,hC'⟩ := h.pieces hm A
  have hq := ratio_pos m
  have hq' := sub_pos.mpr (ratio_lt_one hm)
  refine ⟨(16*Real.pi + 2*C*(1-ratio m)⁻¹) * (ratio m)⁻¹, by positivity, ?_⟩
  intro x y hx hy
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold reconstruct
  rw [← (h.summable hm x).tsum_sub (h.summable hm y)]
  refine holder_tsum hm (abs_nonneg _) (by positivity) (by positivity) _ ?_
    (fun i ↦ piece_lipschitz i x y)
  intro i
  exact (norm_sub_le _ _).trans
    ((add_le_add (hC' i x hx) (hC' i y hy)).trans (le_of_eq (by ring)))

end BeyondBox.ProductDensity
