module

public import BeyondBox.TwistMinimum.Shift

/-!
# Averaging after the integral change of basis
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory BeyondBox.TwistFrames BeyondBox.TwistPlanar
open scoped Classical

namespace BeyondBox.TwistMinimum

open scoped ENNReal

local instance : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem measurable_tile (d g : ℕ) : MeasurableSet (tile d g) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem finite_tile (d g : ℕ) : volume (tile d g) ≠ ∞ := by
  rw [tile, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  finiteness

private theorem area_tile (d g : ℕ) : volume.real (tile d g) = (d:ℝ) * g := by
  rw [tile, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Ico_of_le (Nat.cast_nonneg _),
    Real.volume_real_Ico_of_le (Nat.cast_nonneg _), sub_zero, sub_zero, mul_comm]

private def cell (W T : Set Plane) (v : Vec) : Set Plane :=
  {p | p ∈ W ∧ p - emb v ∈ T}

private theorem area_sum {W : Set Plane} {Y : ℝ} (hw : MeasurableSet W)
    (hs : supported W Y) :
    volume.real W =
    ∑ v ∈ grid Y, volume.real (cell W (tile 1 1) v) := by
  let L := grid Y
  let T := tile 1 1
  have hu : (⋃ v ∈ L, cell W T v) = W := by
    ext p
    refine ⟨?_,fun hp => ?_⟩
    · intro hp
      obtain ⟨v,_,hv⟩ := Set.mem_iUnion₂.mp hp
      exact hv.1
    obtain ⟨v,hv,ht⟩ := tile_exists (Nat.zero_lt_one) (Nat.zero_lt_one) 0 p
    have he : emb v + (p - emb v) ∈ W := by rwa [add_comm, sub_add_cancel]
    exact Set.mem_iUnion₂.mpr ⟨v,mem_pool hv ht (hs _ he).1 (hs _ he).2,hp,ht⟩
  have hdj : Set.PairwiseDisjoint (L : Set Vec) (cell W T) := by
    intro v hv w hw hne
    exact Set.disjoint_left.mpr fun _ hp hq =>
      hne (tile_unique (pool_lat hv) (pool_lat hw) hp.2 hq.2)
  have hm (v) (_ : v ∈ L) : MeasurableSet (cell W T v) :=
    hw.inter
      ((measurable_tile 1 1).preimage (measurable_id.sub measurable_const))
  have hf (v) (_ : v ∈ L) : volume (cell W T v) ≠ ∞ := by
    rw [← measure_preimage_add volume (emb v)]
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (show
        (fun t => emb v + t) ⁻¹' cell W T v ⊆ T from
      fun t ht => by simpa only [add_sub_cancel_left] using
        (show emb v + t - emb v ∈ T from ht.2))) (lt_top_iff_ne_top.mpr (finite_tile 1 1)))
  exact (congrArg volume.real hu.symm).trans (measureReal_biUnion_finset hdj hm hf)

private theorem average {W : Set Plane} {Y : ℝ} (hw : MeasurableSet W)
    (hs : supported W Y) :
    let f := TwistPlanar.count (grid Y) W
    IntegrableOn f (tile 1 1) ∧ (∫ t in tile 1 1, f t) = volume.real W := by
  let L := grid Y
  let T := tile 1 1
  let P (v : Vec) : Set Plane := {t | emb v + t ∈ W}
  let F (v : Vec) := (P v).indicator (fun _ => (1:ℝ))
  have hm (v) : MeasurableSet (P v) :=
    hw.preimage (measurable_const.add measurable_id)
  have hi (v) (_ : v ∈ L) : IntegrableOn (F v) T :=
    (integrableOn_const (finite_tile 1 1)).indicator (hm v)
  have he : TwistPlanar.count L W = fun t => ∑ v ∈ L, F v t := by
    funext t
    simp only [TwistPlanar.count, card_eq_sum_ones, Nat.cast_sum, sum_filter, F, Set.indicator, P,
      Set.mem_ofPred_eq]
    apply sum_congr rfl
    intro v _
    split <;> simp
  change IntegrableOn (TwistPlanar.count L W) T ∧ (∫ t in T, TwistPlanar.count L W t) = _
  rw [he]
  refine ⟨integrable_finsetSum L hi, ?_⟩
  rw [integral_finsetSum L hi, area_sum hw hs]
  apply sum_congr rfl
  intro v _
  have hs : T ∩ P v = (fun t => emb v + t) ⁻¹' cell W T v := by
    ext t
    simp only [P, cell, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      add_sub_cancel_left, and_comm]
  unfold F
  rw [setIntegral_indicator (hm v), hs, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, measure_preimage_add]
  rfl

theorem grid_discrepancy (A B : ℤ) (η U : ℝ) (v w : Vec) {Y : ℝ} (hY : 0 ≤ Y)
    (hs : supported (patch A B η U v w) Y) :
    |TwistPlanar.count (grid Y) (patch A B η U v w) 0 -
      volume.real (patch A B η U v w)| ≤ 24 * (1 + 2 * Y) := by
  let f := TwistPlanar.count (grid Y) (patch A B η U v w)
  let E := 24 * (1 + 2 * Y)
  obtain ⟨hf,he⟩ := average (measurable_patch A B η U v w) hs
  have hh (t) (ht : t ∈ tile 1 1) : |f 0 - f t| ≤ E := shift A B η U v w hY hs ht
  have lo := setIntegral_mono_on (integrableOn_const (C := f 0 - E) (finite_tile 1 1))
    hf (measurable_tile 1 1) (fun t ht => sub_le_comm.mp (abs_le.mp (hh t ht)).2)
  have up := setIntegral_mono_on hf (integrableOn_const (C := f 0 + E) (finite_tile 1 1))
    (measurable_tile 1 1) (fun t ht => by
      have h : -E ≤ f 0 - f t := (abs_le.mp (hh t ht)).1
      change f t ≤ f 0 + E
      linarith)
  rw [setIntegral_const, he, area_tile, smul_eq_mul] at lo up
  simp only [Nat.cast_one,one_mul] at lo up
  change |f 0 - _| ≤ E
  rw [abs_le, le_sub_comm, sub_neg_eq_add, sub_le_comm]
  exact ⟨up,lo⟩

end BeyondBox.TwistMinimum
