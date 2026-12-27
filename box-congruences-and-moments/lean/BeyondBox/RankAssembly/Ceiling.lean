module

public import BeyondBox.RankAssembly.Sector
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Constructing the real ceiling by homogeneity
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial BeyondBox.RankGrid BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankAssembly


variable {A : Type} [MeasurableSpace A] {σ : Measure A} {G : Angular σ}
    {f : ℤ[X]} {n : ℕ} {positive : Bool} {critical : Prop} {D : ℝ}

/-- A measurable unit direction representing each angle. -/
structure Directions (G : Angular σ) where
  ray : A → RealPair
  meas : Measurable ray
  recover : ∀ x : RealPair, x ≠ 0 → rho x • ray (G.angle x) = x

def Allowed (positive : Bool) (z : ℝ) : Prop :=
  z ≠ 0 ∧ (positive = true → 0 < z)

theorem allowed_scale {r z : ℝ} (hr : 0 < r) :
    Allowed positive (r*z) ↔ Allowed positive z := by
  simp [Allowed, hr.ne', mul_pos_iff_of_pos_left hr]

def capRoot (n t : ℕ) (z : ℝ) : ℝ := ((t:ℝ)^2 / |z|) ^ ((n:ℝ)⁻¹)

theorem capRoot_iff {r z : ℝ} (hn : 0 < n) (hr : 0 < r) (hz : z ≠ 0) (t : ℕ) :
    r ≤ capRoot n t z ↔ |r^n * z| ≤ (t:ℝ)^2 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_mul, abs_of_pos (pow_pos hr n), ← le_div_iff₀ (abs_pos.mpr hz)]
  unfold capRoot
  rw [← pow_le_pow_iff_left₀ hr.le (by positivity) hn.ne',
    ← Real.rpow_mul_natCast (by positivity), inv_mul_cancel₀ h.ne', Real.rpow_one]

def ceilingRadius (B : Directions G) (f : ℤ[X]) (n : ℕ) (positive : Bool)
    (critical : Prop) (D : ℝ) (t : ℕ) (x : A) : ℝ :=
  if Allowed positive (val f n (B.ray x)) then
    if critical then capRoot n t (val f n (B.ray x)) else D
  else 0

theorem ceiling (B : Directions G) (h : RegularForm (realForm f n) n)
    (hn : 0 < n) (hD : 0 ≤ D) :
    Ceiling G f n positive critical D (ceilingRadius B f n positive critical D) := by
  constructor
  · intro t
    have hm : Measurable (fun x => val f n (B.ray x)) := h.continuous.measurable.comp B.meas
    have he : MeasurableSet {x | Allowed positive (val f n (B.ray x))} := by
      have h0 := measurableSet_eq_fun hm (measurable_const (a := (0:ℝ)))
      have hp := measurableSet_lt (measurable_const (a := (0:ℝ))) hm
      cases positive
      · simpa [Allowed, Set.compl_ofPred] using h0.compl
      · simpa [Allowed, Set.compl_ofPred, Set.ofPred_and] using h0.compl.inter hp
    unfold ceilingRadius
    apply Measurable.ite he _ measurable_const
    by_cases hc : critical
    · simp only [hc,ite_true,capRoot]
      exact (measurable_const.div (continuous_abs.measurable.comp hm)).pow_const _
    · simp only [hc,ite_false]
      exact measurable_const
  · intro t x
    unfold ceilingRadius
    unfold capRoot
    split_ifs <;> positivity
  · intro t _ x hx hd
    have hr := rho_pos hx
    have hv : val f n x = rho x ^ n * val f n (B.ray (G.angle x)) := by
      have he := h.homogeneous (rho x) (B.ray (G.angle x))
      rw [B.recover x hx] at he
      exact he
    rw [clip, ← and_assoc]
    change rho x ≤ _ ↔ Allowed positive (val f n x) ∧
      (critical → |val f n x| ≤ (t:ℝ)^2)
    rw [hv, allowed_scale (pow_pos hr _), ceilingRadius]
    by_cases ha : Allowed positive (val f n (B.ray (G.angle x)))
    · rw [ite_eq_left ha, and_iff_right ha]
      by_cases hc : critical
      · simp only [hc,ite_true,true_implies]
        exact capRoot_iff hn hr ha.1 t
      · simp [hc,hd]
    · simp [ha,hr.not_ge]

end BeyondBox.RankAssembly
