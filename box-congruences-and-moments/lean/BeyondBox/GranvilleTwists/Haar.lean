module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Haar probabilities of finite additive quotient events
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [CompactSpace A]

/-- Normalize additive Haar measure by the entire compact group. -/
def whole (A : Type*) [AddCommGroup A] [TopologicalSpace A] [CompactSpace A] :
    PositiveCompacts A :=
  ⟨⟨Set.univ,isCompact_univ⟩,by change (interior (Set.univ : Set A)).Nonempty; simp⟩

def normalizedHaar (S : Set A) : ℝ :=
  let _ := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  (Measure.addHaarMeasure (whole A)).real S

variable {B : Type*} [AddCommGroup B] [Fintype B]

/-- A surjective reduction onto a finite additive group gives equal
Haar mass to every fibre. Closedness of its kernel suffices. -/
theorem cylinder (f : A →+ B) (onto : Function.Surjective f)
    (hc : IsClosed (f ⁻¹' {0})) (S : Finset B) :
    normalizedHaar (f ⁻¹' (S : Set B)) = (S.card:ℝ)/Fintype.card B := by
  let _ := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  let μ := Measure.addHaarMeasure (whole A)
  let _ : IsAddLeftInvariant μ := by unfold μ; infer_instance
  have hμ : μ Set.univ = 1 := Measure.addHaarMeasure_self (K₀ := whole A)
  let _ : IsProbabilityMeasure μ := ⟨hμ⟩
  have hfiber (b : B) :
      MeasurableSet (f ⁻¹' {b}) ∧ μ.real (f ⁻¹' {b}) = μ.real (f ⁻¹' {0}) := by
    obtain ⟨a,ha⟩ := onto b
    have he : f ⁻¹' {b} = (fun x ↦ -a+x) ⁻¹' (f ⁻¹' {0}) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff,map_add,map_neg,ha]
      rw [add_comm,← sub_eq_add_neg,sub_eq_zero]
    rw [he]
    exact ⟨(hc.preimage (continuous_const.add continuous_id)).measurableSet,
      by simp only [measureReal_def,measure_preimage_add]⟩
  have hm (T : Finset B) : μ.real (f ⁻¹' (T : Set B)) =
      T.card * μ.real (f ⁻¹' {0}) := by
    rw [← sum_measureReal_preimage_singleton T (fun b _ ↦ (hfiber b).1)]
    rw [sum_congr rfl (fun b _ ↦ (hfiber b).2),sum_const,nsmul_eq_mul]
  have h1 := hm univ
  rw [coe_univ,Set.preimage_univ,measureReal_def,hμ,ENNReal.toReal_one,card_univ] at h1
  change μ.real (f ⁻¹' (S : Set B)) = _
  rw [hm,eq_div_iff (by exact_mod_cast Fintype.card_pos.ne' : (Fintype.card B:ℝ) ≠ 0),mul_assoc,mul_comm _ (Fintype.card B:ℝ),
    ← h1,mul_one]

end BeyondBox.GranvilleTwists
