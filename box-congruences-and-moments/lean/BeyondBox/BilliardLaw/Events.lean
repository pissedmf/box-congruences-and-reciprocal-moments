module

public import BeyondBox.BilliardLaw.Neighbors
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Lebesgue measure of windows and their intersections
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory

def event (B : Finset ℕ) (i : ℕ) (t : ℝ) : Set ℝ :=
  ⋃ p ∈ goodPairs B, window i t p

theorem measurable_event (B : Finset ℕ) (i : ℕ) (t : ℝ) :
    MeasurableSet (event B i t) := by
  exact (goodPairs B).measurableSet_biUnion fun _ _ => measurableSet_Icc

theorem compact_event (B : Finset ℕ) (i : ℕ) (t : ℝ) :
    IsCompact (event B i t) := by
  exact (goodPairs B).isCompact_biUnion fun _ _ => isCompact_Icc

theorem event_subset {i : ℕ} {B : Finset ℕ} (hB : ∀ n ∈ B, Balanced i n)
    {t : ℝ} (ht : t ≤ 1/100) : event B i t ⊆ Set.Icc (1/2) 2 := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := Set.mem_iUnion₂.mp hx
  have hr := reduced_of_pair hB hp
  have hd := hr.den.bounds
  have hn := hr.num.bounds
  have h₀ : 0 < (p.2 : ℝ) := (X_pos i).trans_le hd.1
  have h₁ : (3/4 : ℝ) ≤ center p := (le_div_iff₀ h₀).mpr (by linarith)
  have h₂ : center p ≤ (5/4 : ℝ) := (div_le_iff₀ h₀).mpr (by linarith)
  have h₃ : radius i t ≤ 1/100 := (div_le_iff₀ (sq_pos_of_pos (X_pos i))).mpr
    (by nlinarith [X_one_le i])
  rw [window, Set.mem_Icc] at hx
  constructor <;> linarith

theorem window_measure (i : ℕ) {t : ℝ} (ht : 0 ≤ t) (p : ℕ × ℕ) :
    volume.real (window i t p) = 2 * radius i t := by
  have h : 0 ≤ radius i t := by unfold radius; positivity
  rw [window, volume_real_Icc_of_le (by linarith)]
  ring

theorem event_measure {i : ℕ} {B : Finset ℕ} (hB : ∀ n ∈ B, Balanced i n)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/100) :
    volume.real (event B i t) = (goodPairs B).card * (2 * radius i t) := by
  have hd : Set.PairwiseDisjoint ((goodPairs B : Finset _) : Set (ℕ × ℕ)) (window i t) :=
    fun _ hp _ hq hne => (reduced_of_pair hB hp).disjoint (reduced_of_pair hB hq) ht ht' hne
  rw [event, measureReal_biUnion_finset hd (fun _ _ => measurableSet_Icc)
    (fun _ _ => by unfold window; finiteness)]
  simp_rw [window_measure _ ht.le, sum_const, nsmul_eq_mul]

theorem overlap_cover (B D : Finset ℕ) (i j : ℕ) (t u : ℝ) :
    event B i t ∩ event D j u ⊆ ⋃ p ∈ goodPairs B, ⋃ q ∈ neighbors p D i j t u,
      window j u q := by
  rintro x ⟨hx,hy⟩
  obtain ⟨p,hp,hp'⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨q,hq,hq'⟩ := Set.mem_iUnion₂.mp hy
  exact Set.mem_iUnion₂.mpr ⟨p,hp,Set.mem_iUnion₂.mpr
    ⟨q,mem_filter.mpr ⟨hq,x,hp',hq'⟩,hq'⟩⟩

theorem overlap_count {B D : Finset ℕ} {i j : ℕ} {t u L : ℝ} (hu : 0 < u)
    (hb : ∀ p ∈ goodPairs B, ((neighbors p D i j t u).card : ℝ) ≤ L) :
    volume.real (event B i t ∩ event D j u) ≤ (goodPairs B).card * (L * (2 * radius j u)) := by
  have hs : (⋃ p ∈ goodPairs B, ⋃ q ∈ neighbors p D i j t u, window j u q) ⊆ event D j u := by
    intro x hx
    obtain ⟨p,_,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨q,hq,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨q,(mem_filter.mp hq).1,hx⟩
  have hf := measure_ne_top_of_subset («μ» := volume) hs (compact_event D j u).measure_lt_top.ne
  refine (measureReal_mono (overlap_cover B D i j t u) hf).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => (measureReal_biUnion_finset_le _ _).trans ?_
  simp_rw [window_measure _ hu.le, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hb p hp) (by unfold radius; positivity)

end BeyondBox.BilliardLaw
