module

public import BeyondBox.TwistDirections.Residue
public import BeyondBox.TwistDirections.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Removing the unrestricted part of a profile at the bad primes
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology ENNReal

variable {P : Type*} {n : ℕ} {m : P → Fin n → ℕ} {w : P → ℝ}
  {C : ℝ} {D : Set (Fin n → ℝ)}

def mass (m : P → Fin n → ℕ) (w : P → ℝ) (D : Set (Fin n → ℝ)) (X : ℝ) :=
  ∑' p, if exponents m X p ∈ D then w p else 0

theorem profile_real_eq [Countable P] (hw : ∀ p, 0 ≤ w p)
    (hD : MeasurableSet D) {X : ℝ} (hX : 1 < X) :
    (profileMeasure m w X).real D = mass m w D X / Real.log X ^ n := by
  have hlog := Real.log_pos hX
  rw [← integral_indicator_one hD, profileMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), div_eq_inv_mul]
  congr 1
  apply tsum_congr
  intro p
  by_cases h : exponents m X p ∈ D <;> simp [h, ENNReal.toReal_ofReal (hw p)]

theorem Factorization.mass_limit [Countable P] (F : Factorization m w C)
    (hw : ∀ p, 0 ≤ w p) (hD : IsCompact D) (hD' : D ⊆ orthant n)
    (hbd : volume (frontier D) = 0) :
    Tendsto (fun X => mass m w D X / Real.log X ^ n) atTop
      (𝓝 (C * volume.real D)) := by
  refine (F.jordan hw hD hD' hbd).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX using
    profile_real_eq hw hD.measurableSet hX

/-- A weight multiplied by a positive power of the bad part. -/
def tilt (bad : P → ℕ) (ν : ℝ) (w : P → ℝ) (p : P) := w p * (bad p : ℝ)^ν

structure Weight (m : P → Fin n → ℕ) (bad : P → ℕ) (w : P → ℝ) (C : ℝ) where
  nonneg : ∀ p, 0 ≤ w p
  base : Factorization m w C
  ν : ℝ
  hν : 0 < ν
  C' : ℝ
  tilted : Factorization m (tilt bad ν w) C'

variable {bad : P → ℕ} {δ L : ℝ}

theorem moment_zero (x : Fin n → ℝ) : moment 0 x = Real.exp (-total x) := by
  simp [moment, total, ← Real.exp_sum]

private theorem cut_sandwich {f b r : P → ℝ} {S : Finset P}
    (hf : ∀ p, 0 ≤ f p) (hr : ∀ p, 0 ≤ r p) (hs : Summable r)
    (hS : ∀ p ∈ S, f p = b p) (h : ∀ p ∉ S, f p ≤ r p) :
    (∑ p ∈ S, b p) ≤ ∑' p, f p ∧ (∑' p, f p) ≤ (∑ p ∈ S, b p) + ∑' p, r p := by
  let a := fun p => if p ∈ S then f p else 0
  have ha : HasSum a (∑ p ∈ S, b p) := by
    have he : ∑ p ∈ S, a p = ∑ p ∈ S, b p :=
      sum_congr rfl fun p hp => by simp [a, hp, hS p hp]
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by simp [a,hp]
  have hle : f ≤ fun p => a p + r p := by
    intro p
    by_cases hp : p ∈ S
    · simpa [a, hp] using hr p
    · simpa [a, hp] using h p hp
  have hsf := Summable.of_nonneg_of_le hf hle (ha.summable.add hs)
  exact ⟨hasSum_le (fun p => by by_cases hp : p ∈ S <;> simp [a, hp, hf]) ha hsf.hasSum,
    hasSum_le hle hsf.hasSum (ha.add hs.hasSum)⟩

theorem Weight.mass_sandwich (F : Weight m bad w C) (hD : ∀ t ∈ D, total t ≤ L)
    {X : ℝ} (hX : 1 < X) (S : Finset P)
    (hS : ∀ p, p ∈ S ↔ exponents m X p ∈ D ∧ (bad p : ℝ) ≤ X^δ) :
    (∑ p ∈ S, w p) ≤ mass m w D X ∧
    mass m w D X ≤ (∑ p ∈ S, w p) + ((X^δ)^(-F.ν) * Real.exp L) *
      ∑' p, term m (tilt bad F.ν w) (ray (fun _ => (1:ℝ)) X) p := by
  let b := (X^δ)^(-F.ν) * Real.exp L
  have hX0 : 0 < X := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hr : ∀ p, term m (tilt bad F.ν w) (ray (fun _ => (1:ℝ)) X) p =
      w p * (bad p : ℝ)^F.ν * Real.exp (-total (exponents m X p)) := by
    intro p
    have hh := moment_eq_term (m := m) (w := tilt bad F.ν w) 0 X p
    simpa [tilt, moment_zero] using hh.symm
  rw [← tsum_mul_left]
  refine cut_sandwich (f := fun p => if exponents m X p ∈ D then w p else 0)
    (fun p => by split <;> simp [F.nonneg]) ?_ ?_ ?_ ?_
  · intro p
    rw [hr]
    have := F.nonneg p
    exact mul_nonneg hb.le (by positivity)
  · exact (F.tilted.series _ (ray_pos (u := fun _ => (1:ℝ)) (by intro; simp) hX)).summable.mul_left _
  · intro p hp
    exact ite_eq_left ((hS p).mp hp).1
  · intro p hp
    rw [hr]
    have hwp := F.nonneg p
    by_cases ht : exponents m X p ∈ D
    · rw [ite_eq_left ht]
      have hbad : X^δ < (bad p : ℝ) :=
        lt_of_not_ge fun h => hp ((hS p).mpr ⟨ht,h⟩)
      have h1 : 1 ≤ (X^δ)^(-F.ν) * (bad p : ℝ)^F.ν := by
        rw [Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
        exact Real.rpow_le_rpow (by positivity) hbad.le F.hν.le
      have h2 : 1 ≤ Real.exp L * Real.exp (-total (exponents m X p)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith [hD _ ht]
      have hu := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h1 h2) hwp
      linarith
    · rw [ite_eq_right ht]
      exact mul_nonneg hb.le (by positivity)

theorem Weight.finite_limit [Countable P] (F : Weight m bad w C) (hδ : 0 < δ)
    (hD : IsCompact D) (hD' : D ⊆ orthant n) (hbd : volume (frontier D) = 0)
    (hL : ∀ t ∈ D, total t ≤ L) (S : ℝ → Finset P)
    (hS : ∀ᶠ X in atTop, ∀ p, p ∈ S X ↔ exponents m X p ∈ D ∧ (bad p : ℝ) ≤ X^δ) :
    Tendsto (fun X => (∑ p ∈ S X, w p) / Real.log X ^ n) atTop
      (𝓝 (C * volume.real D)) := by
  have hT := F.base.mass_limit F.nonneg hD hD' hbd
  have hE := (((tendsto_rpow_neg_atTop F.hν).comp (tendsto_rpow_atTop hδ)).mul_const
    (Real.exp L)).mul (F.tilted.laplace (u := fun _ => (1:ℝ)) (by intro; simp))
  rw [zero_mul, zero_mul] at hE
  have hl := hT.sub hE
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hT
  · filter_upwards [eventually_gt_atTop (1:ℝ), hS] with X hX hs
    have hlog := Real.log_pos hX
    change _ - ((X^δ)^(-F.ν) * Real.exp L) * (_ / _) ≤ _
    rw [← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right
      (sub_le_iff_le_add.mpr (F.mass_sandwich hL hX (S X) hs).2) (by positivity)
  · filter_upwards [eventually_gt_atTop (1:ℝ), hS] with X hX hs
    have hlog := Real.log_pos hX
    exact div_le_div_of_nonneg_right (F.mass_sandwich hL hX (S X) hs).1 (by positivity)

end BeyondBox.TwistDirections
