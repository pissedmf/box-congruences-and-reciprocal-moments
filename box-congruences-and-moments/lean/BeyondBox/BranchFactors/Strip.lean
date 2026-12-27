module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Volume of a family of inclined strips
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped Classical

namespace BeyondBox.BranchFactors

open scoped ENNReal

def strip (R w c : ℝ) := {z : ℝ × ℝ | z.1 ∈ Set.Icc (-R) R ∧ |z.2 - c * z.1| ≤ w}

theorem strip_measurable (R w c : ℝ) : MeasurableSet (strip R w c) :=
  by
    have h : Continuous (fun z : ℝ × ℝ => |z.2 - c * z.1|) :=
      (continuous_snd.sub (continuous_const.mul continuous_fst)).abs
    exact (measurable_fst measurableSet_Icc).inter (measurableSet_le h.measurable measurable_const)

theorem strip_volume {R w : ℝ} (hw : 0 ≤ w) (c : ℝ) :
    volume (strip R w c) = ENNReal.ofReal (4 * w * R) := by
  have sectionEq : (fun x : ℝ => volume (Prod.mk x ⁻¹' strip R w c)) =
      (Set.Icc (-R) R).indicator (fun _ => ENNReal.ofReal (2*w)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-R) R
    · have h : Prod.mk x ⁻¹' strip R w c = Set.Icc (c*x-w) (c*x+w) := by
        ext y
        change (x ∈ Set.Icc (-R) R ∧ |y-c*x| ≤ w) ↔ (c*x-w ≤ y ∧ y ≤ c*x+w)
        rw [and_iff_right hx,abs_le]
        constructor <;> intro h <;> constructor <;> linarith
      rw [h,Real.volume_Icc,Set.indicator_of_mem hx]
      ring_nf
    · have h : Prod.mk x ⁻¹' strip R w c = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => hx h.1
      rw [h,measure_empty,Set.indicator_of_notMem hx]
  rw [Measure.volume_eq_prod,Measure.prod_apply (strip_measurable _ _ _),sectionEq,
    lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

def strips (S : Finset ℝ) (R w : ℝ) := ⋃ c ∈ S, strip R w c

theorem strips_volume (S : Finset ℝ) {R w : ℝ} (hw : 0 ≤ w) :
    volume (strips S R w) ≤ ENNReal.ofReal (S.card * (4 * w * R)) := by
  refine (measure_biUnion_finset_le S (strip R w)).trans_eq ?_
  simp only [strip_volume hw,sum_const,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (show 0 ≤ (S.card:ℝ) by positivity),ENNReal.ofReal_natCast]

theorem swap_strips (S : Finset ℝ) (R w : ℝ) :
    volume (Prod.swap ⁻¹' strips S R w) = volume (strips S R w) := by
  have hm : MeasurableSet (strips S R w) :=
    S.measurableSet_biUnion fun i _ => strip_measurable _ _ _
  rw [Measure.volume_eq_prod,← Measure.map_apply measurable_swap hm,Measure.prod_swap]

end BeyondBox.BranchFactors
