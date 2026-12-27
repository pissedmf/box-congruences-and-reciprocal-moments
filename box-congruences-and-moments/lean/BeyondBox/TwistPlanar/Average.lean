module

public import BeyondBox.TwistPlanar.Crossing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Averaging the lattice count over its rectangular fundamental region
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory BeyondBox.TwistFrames BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.TwistPlanar

open scoped ENNReal

local instance : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem measurable_win (A B : ℤ) (η U : ℝ) : MeasurableSet (win A B η U) := by
  exact (measurableSet_Ioc.preimage (realQ_continuous A B).measurable).inter
    ((measurableSet_le continuous_fst.abs.measurable measurable_const).inter
      (measurableSet_le continuous_snd.abs.measurable measurable_const))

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

private theorem area_sum (A B : ℤ) (η U : ℝ) {d g : ℕ} (hd : 0 < d) (hg : 0 < g) (r : ℕ) :
    volume.real (win A B η U) =
    ∑ v ∈ pool d g r (U/η), volume.real (cell (win A B η U) (tile d g) v) := by
  let L := pool d g r (U/η)
  let W := win A B η U
  let T := tile d g
  have hu : (⋃ v ∈ L, cell W T v) = W := by
    ext p
    refine ⟨?_,fun hp => ?_⟩
    · intro hp
      obtain ⟨v,_,hv⟩ := Set.mem_iUnion₂.mp hp
      exact hv.1
    obtain ⟨v,hv,ht⟩ := tile_exists hd hg r p
    have he : emb v + (p - emb v) ∈ W := by rwa [add_comm, sub_add_cancel]
    exact Set.mem_iUnion₂.mpr ⟨v,mem_pool hv ht he.2.1 he.2.2,hp,ht⟩
  have hdj : Set.PairwiseDisjoint (L : Set Vec) (cell W T) := by
    intro v hv w hw hne
    exact Set.disjoint_left.mpr fun _ hp hq =>
      hne (tile_unique (pool_lat hv) (pool_lat hw) hp.2 hq.2)
  have hm (v) (_ : v ∈ L) : MeasurableSet (cell W T v) :=
    (measurable_win A B η U).inter
      ((measurable_tile d g).preimage (measurable_id.sub measurable_const))
  have hf (v) (_ : v ∈ L) : volume (cell W T v) ≠ ∞ := by
    rw [← measure_preimage_add volume (emb v)]
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (show
        (fun t => emb v + t) ⁻¹' cell W T v ⊆ T from
      fun t ht => by simpa only [add_sub_cancel_left] using
        (show emb v + t - emb v ∈ T from ht.2))) (lt_top_iff_ne_top.mpr (finite_tile d g)))
  exact (congrArg volume.real hu.symm).trans (measureReal_biUnion_finset hdj hm hf)

private theorem average (A B : ℤ) (η U : ℝ) {d g : ℕ} (hd : 0 < d) (hg : 0 < g) (r : ℕ) :
    let f := count (pool d g r (U/η)) (win A B η U)
    IntegrableOn f (tile d g) ∧ (∫ t in tile d g, f t) = volume.real (win A B η U) := by
  let L := pool d g r (U/η)
  let W := win A B η U
  let T := tile d g
  let P (v : Vec) : Set Plane := {t | emb v + t ∈ W}
  let F (v : Vec) := (P v).indicator (fun _ => (1:ℝ))
  have hm (v) : MeasurableSet (P v) :=
    (measurable_win A B η U).preimage (measurable_const.add measurable_id)
  have hi (v) (_ : v ∈ L) : IntegrableOn (F v) T :=
    (integrableOn_const (finite_tile d g)).indicator (hm v)
  have he : count L W = fun t => ∑ v ∈ L, F v t := by
    funext t
    simp only [count, card_eq_sum_ones, Nat.cast_sum, sum_filter, F, Set.indicator, P,
      Set.mem_ofPred_eq]
    apply sum_congr rfl
    intro v _
    split <;> simp
  change IntegrableOn (count L W) T ∧ (∫ t in T, count L W t) = _
  rw [he]
  refine ⟨integrable_finsetSum L hi, ?_⟩
  rw [integral_finsetSum L hi, area_sum A B η U hd hg r]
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

/-- The density of all lattice points is reciprocal determinant. -/
theorem discrepancy (A B : ℤ) {η U : ℝ} (hη : 0 < η) (hU : 0 < U)
    {d g : ℕ} (hd : 0 < d) (hg : 0 < g) (r : ℕ) :
    |count (pool d g r (U/η)) (win A B η U) 0 -
      volume.real (win A B η U) / ((d:ℝ)*g)| ≤ 20 * (1 + 2 * (U/η)) := by
  let f := count (pool d g r (U/η)) (win A B η U)
  let E := 20 * (1 + 2 * (U/η))
  obtain ⟨hf,he⟩ := average A B η U hd hg r
  have hh (t) (ht : t ∈ tile d g) : |f 0 - f t| ≤ E := count_shift A B hη hU ht
  have lo := setIntegral_mono_on (integrableOn_const (C := f 0 - E) (finite_tile d g))
    hf (measurable_tile d g) (fun t ht => sub_le_comm.mp (abs_le.mp (hh t ht)).2)
  have up := setIntegral_mono_on hf (integrableOn_const (C := f 0 + E) (finite_tile d g))
    (measurable_tile d g) (fun t ht => by
      have h : -E ≤ f 0 - f t := (abs_le.mp (hh t ht)).1
      change f t ≤ f 0 + E
      linarith)
  rw [setIntegral_const, he, area_tile, smul_eq_mul] at lo up
  have hpos : 0 < (d:ℝ)*g := by positivity
  change |f 0 - _| ≤ E
  rw [abs_le, le_sub_comm, sub_neg_eq_add, div_le_iff₀ hpos, sub_le_comm, le_div_iff₀ hpos]
  exact ⟨by rwa [mul_comm _ ((d:ℝ)*g)], by rwa [mul_comm _ ((d:ℝ)*g)]⟩

end BeyondBox.TwistPlanar
