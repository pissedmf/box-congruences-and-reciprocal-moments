module

public import BeyondBox.GranvilleCount.Leading
public import BeyondBox.GranvilleCount.Scale
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Real volumes for unary polynomials
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ENNReal

def lineBody (p : ℝ[X]) (T : ℝ) (m : ℕ) :=
  {x | |x| ≤ heightCap T ∧ 0 < |p.eval x| ∧
    |p.eval x| ≤ T^(p.natDegree:ℝ) * (m:ℝ)^2}

def lineVol (p : ℝ[X]) (T : ℝ) (m : ℕ) := volume.real (lineBody p T m)

def leadingVolume (p : ℝ[X]) :=
  volume.real {x : ℝ | 0 < |p.leadingCoeff * x^p.natDegree| ∧
    |p.leadingCoeff * x^p.natDegree| ≤ 1}

variable {p : ℝ[X]}

theorem leadingVolume_eq (hd : 0 < p.natDegree) :
    leadingVolume p = 2 * realRadius p := by
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  have ha := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have hr := realRadius_pos hp
  have he : {x : ℝ | 0 < |p.leadingCoeff * x^p.natDegree| ∧
      |p.leadingCoeff * x^p.natDegree| ≤ 1} =
      Icc (-realRadius p) (realRadius p) \ {0} := by
    have h1 : |p.leadingCoeff| * (realRadius p)^p.natDegree = 1 := by
      simpa only [mul_one, one_pow] using realRadius_eq hp hd 1
    ext x
    have h₂ : |p.leadingCoeff * x^p.natDegree| ≤ 1 ↔ |x| ≤ realRadius p := by
      rw [abs_mul, abs_pow, ← h1, mul_le_mul_iff_right₀ ha,
        pow_le_pow_iff_left₀ (abs_nonneg x) hr.le hd.ne']
    rw [mem_ofPred_eq, abs_pos, h₂, abs_le, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
    by_cases hx : x = 0
    · simp [hx, zero_pow hd.ne']
    · simp [hx, mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hx)]
  rw [leadingVolume, he, measureReal_def, measure_sdiff_null (measure_singleton _),
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ realRadius p - -realRadius p)]
  ring

theorem leadingVolume_pos (hd : 0 < p.natDegree) : 0 < leadingVolume p := by
  rw [leadingVolume_eq hd]
  exact mul_pos (by norm_num) (realRadius_pos (by intro h; simp [h] at hd))

theorem lineVol_envelope (hd : 0 < p.natDegree) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 0 < m →
      let R := realRadius p * radius T m p.natDegree
      lineVol p T m ≤ 2*(R+K) ∧
        (R ≤ heightCap T → 2*(R-K) ≤ lineVol p T m) := by
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨K, hK, h⟩ := sublevel_sandwich (p := p) hn
  refine ⟨K,hK,fun T ht m hm ↦ ?_⟩
  let U := radius T m p.natDegree
  let R := realRadius p * U
  have hu := radius_pos (zero_lt_one.trans_le ht) hm p.natDegree
  have hr : 0 < R := mul_pos (realRadius_pos hp) hu
  have he : U^p.natDegree = T^(p.natDegree:ℝ) * (m:ℝ)^2 := by
    rw [Real.rpow_natCast, show U = radius T m p.natDegree from rfl, radius_degree hd]
  have hub : lineBody p T m ⊆ Icc (-(R+K)) (R+K) := by
    intro x hx
    exact abs_le.mp ((h U hu x).1 (hx.2.2.trans_eq he.symm))
  constructor
  · refine (measureReal_mono hub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    change R + K - -(R + K) = 2 * (R + K)
    ring
  · intro hR
    have ht' : R ≤ heightCap T := hR
    have hs : Icc (-(R-K)) (R-K) \ {x | p.IsRoot x} ⊆ lineBody p T m := by
      intro x hx
      have hh : |x| ≤ R-K := abs_le.mpr hx.1
      exact ⟨hh.trans (by linarith : R-K ≤ heightCap T), abs_pos.mpr hx.2,
        ((h U hu x).2 hh).trans_eq he⟩
    have hh := measureReal_mono hs (μ := volume)
      (measure_ne_top_of_subset hub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    rw [measureReal_def, measure_sdiff_null ((finite_setOfPred_isRoot hp).measure_zero _),
      ← measureReal_def, Real.volume_real_Icc] at hh
    change 2 * (R-K) ≤ _
    exact (le_max_of_le_left (by linarith)).trans hh

theorem lineVol_estimate (hd : 3 ≤ p.natDegree) :
    VolumeEstimate 1 (exponent 1 p.natDegree) (leadingVolume p) (lineVol p) := by
  have hd' : 0 < p.natDegree := by omega
  have hp : p ≠ 0 := by intro h; simp [h] at hd'
  have ha := realRadius_pos hp
  obtain ⟨K,hK,h⟩ := lineVol_envelope hd'
  refine unary_volume (n := p.natDegree) (C := 2 * (realRadius p + K)) (by linarith) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1200)).eventually
      (eventually_ge_atTop (realRadius p))] with T ht hT
  intro m hm
  obtain ⟨hu,hl⟩ := h T ht m hm
  have hr := ht.trans (radius_large ht hm p.natDegree)
  have hr' := zero_lt_one.trans_le hr
  constructor
  · rw [abs_of_nonneg (show 0 ≤ lineVol p T m from measureReal_nonneg)]
    linarith only [hu, le_mul_of_one_le_right (by linarith : 0 ≤ K) hr]
  · intro hm'
    specialize hl ((le_div_iff₀ hr').mp (hT.trans (room hd ht hm hm')))
    rw [leadingVolume_eq hd', abs_le]
    constructor <;> linarith

end BeyondBox.GranvilleCount
