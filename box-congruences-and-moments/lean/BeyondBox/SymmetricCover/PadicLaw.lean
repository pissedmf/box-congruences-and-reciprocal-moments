module

public import BeyondBox.SymmetricCover.Mass
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Normalized additive Haar mass on the p-adic integers
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped Function

variable {p : ℕ} [Fact p.Prime]

theorem padic_local (x : ℤ_[p]) (h : ¬(p : ℤ_[p]) ∣ x) : IsUnit x := by
  by_contra hu
  exact h ((PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hu))

theorem padic_level {x : ℤ_[p]} (hx : x ≠ 0) :
    Level (p : ℤ_[p]) x x.valuation := by
  refine ⟨PadicInt.unitCoeff hx, ?_, ?_⟩
  · rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_units]
    exact lt_irrefl _
  · rw [mul_comm]
    exact PadicInt.unitCoeff_spec hx

theorem padic_ball_fibre (x y : ℤ_[p]) (n : ℕ) :
    y ∈ ball (p : ℤ_[p]) x n ↔ PadicInt.toZModPow n y = PadicInt.toZModPow n x := by
  change (p : ℤ_[p]) ^ n ∣ y - x ↔ _
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]

theorem padic_ball_measurable (x : ℤ_[p]) (n : ℕ) :
    MeasurableSet (ball (p : ℤ_[p]) x n) := by
  have he : ball (p : ℤ_[p]) x n = Metric.closedBall x ((p : ℝ) ^ (-(n : ℤ))) := by
    ext y
    rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton]
    rfl
  rw [he]
  exact Metric.isClosed_closedBall.measurableSet

theorem Cylinder.measurable {s : Set ℤ_[p]} (hs : Cylinder (p : ℤ_[p]) s) :
    MeasurableSet s := by
  induction hs with
  | residue x n => exact padic_ball_measurable x n
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | diff _ _ ih₁ ih₂ => exact ih₁.diff ih₂

variable (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ] [IsAddRightInvariant μ]

theorem padic_residue_mass (x : ℤ_[p]) (n : ℕ) :
    μ.real (ball (p : ℤ_[p]) x n) = ((p : ℝ)⁻¹) ^ n := by
  let f (i : ZMod (p ^ n)) := ball (p : ℤ_[p]) (i.val : ℤ_[p]) n
  have hf (i : ZMod (p ^ n)) (y : ℤ_[p]) :
      y ∈ f i ↔ PadicInt.toZModPow n y = i := by
    unfold f
    rw [padic_ball_fibre, map_natCast, ZMod.natCast_zmod_val]
  have hu : (⋃ i, f i) = univ := by
    ext y
    simp only [mem_iUnion, hf, mem_univ, iff_true]
    exact ⟨_, rfl⟩
  have hd : Pairwise (Disjoint on f) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun {y} hy hy' =>
      hij (((hf i y).mp hy).symm.trans ((hf j y).mp hy'))
  have hm (i : ZMod (p ^ n)) : μ.real (f i) = μ.real (ball (p : ℤ_[p]) x n) := by
    have he : f i = (fun y => y + (x - (i.val : ℤ_[p]))) ⁻¹' ball (p : ℤ_[p]) x n := by
      ext y
      change (p : ℤ_[p]) ^ n ∣ y - i.val ↔ (p : ℤ_[p]) ^ n ∣ y + (x - i.val) - x
      rw [show y + (x - (i.val : ℤ_[p])) - x = y - i.val by ring]
    rw [he, measureReal_def, measure_preimage_add_right]
    rfl
  have h := measureReal_iUnion_fintype (μ := μ) hd (fun _ => padic_ball_measurable _ _)
  rw [hu, probReal_univ] at h
  simp only [hm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow] at h
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero _ hp.ne'), mul_comm]
  exact h.symm

/-- The cylinder law used in the lifting calculations follows solely from
the probability normalization and translation invariance of Haar measure. -/
def padicLaw : BallLaw (p : ℤ_[p]) p where
  mass := μ.real
  residue := padic_residue_mass μ
  additive := fun _ _ _ ht hd => measureReal_union hd ht.measurable

end BeyondBox.SymmetricCover
