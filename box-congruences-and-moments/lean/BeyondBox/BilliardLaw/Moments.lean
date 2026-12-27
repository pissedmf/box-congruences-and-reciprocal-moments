module

public import BeyondBox.BilliardLaw.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# First and second moments of counting functions
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory

def bit (s : Set ℝ) : ℝ → ℝ := s.indicator (fun _ => 1)

theorem bit_int {s : Set ℝ} (hm : MeasurableSet s) (hf : volume s ≠ ⊤) :
    Integrable (bit s) volume := (integrable_indicator_iff hm).mpr (integrableOn_const (C := (1:ℝ)) hf)

theorem bit_mass {s : Set ℝ} (hm : MeasurableSet s) :
    ∫ x, bit s x = volume.real s := integral_indicator_one hm

theorem bit_pair (s t : Set ℝ) (x : ℝ) :
    bit s x * bit t x = bit (s ∩ t) x := by
  by_cases h : x ∈ s <;> by_cases h' : x ∈ t <;> simp [bit,h,h']

theorem moment_lower (E : ℕ → Set ℝ) (s : Finset ℕ)
    (hm : ∀ i ∈ s, MeasurableSet (E i))
    (hf : ∀ i ∈ s, volume (E i) ≠ ⊤) (L : ℝ) :
    2 * L * (∑ i ∈ s, volume.real (E i)) -
        (∑ i ∈ s, ∑ j ∈ s, volume.real (E i ∩ E j)) ≤
      L ^ 2 * volume.real (⋃ i ∈ s, E i) := by
  let U := ⋃ i ∈ s, E i
  let f := fun x => ∑ i ∈ s, bit (E i) x
  let g := fun x => ∑ i ∈ s, ∑ j ∈ s, bit (E i ∩ E j) x
  have hmU : MeasurableSet U := s.measurableSet_biUnion hm
  have hfU : volume U ≠ ⊤ := measure_biUnion_ne_top s.finite_toSet hf
  have h₁ (i : ℕ) (hi : i ∈ s) := bit_int (hm i hi) (hf i hi)
  have h₂ (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :=
    bit_int ((hm i hi).inter (hm j hj)) (measure_ne_top_of_subset Set.inter_subset_left (hf i hi))
  have h₃ (i : ℕ) (hi : i ∈ s) := integrable_finsetSum s (h₂ i hi)
  have hfi : Integrable f volume := integrable_finsetSum s h₁
  have hgi : Integrable g volume := integrable_finsetSum s h₃
  have hpoint : (fun x => 2 * L * f x - g x) ≤ (fun x => L ^ 2 * bit U x) := by
    intro x
    have he : g x = f x ^ 2 := by
      unfold f g
      rw [sq, sum_mul_sum]
      simp_rw [bit_pair]
    change 2 * L * f x - g x ≤ L ^ 2 * bit U x
    rw [he]
    by_cases hx : x ∈ U
    · rw [bit, Set.indicator_of_mem hx]
      nlinarith [sq_nonneg (f x - L)]
    · have hzero : f x = 0 := by
        refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
        exact fun h => hx (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩)
      simp [hzero,bit,hx]
  have h := integral_mono ((hfi.const_mul (2*L)).sub hgi)
    ((bit_int hmU hfU).const_mul (L ^ 2)) hpoint
  have hf' : ∫ x, f x = ∑ i ∈ s, volume.real (E i) := by
    unfold f
    rw [integral_finsetSum s h₁]
    exact sum_congr rfl fun i hi => bit_mass (hm i hi)
  have hg' : ∫ x, g x = ∑ i ∈ s, ∑ j ∈ s, volume.real (E i ∩ E j) := by
    unfold g
    rw [integral_finsetSum s h₃]
    refine sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum s (h₂ i hi)]
    exact sum_congr rfl fun j hj => bit_mass ((hm i hi).inter (hm j hj))
  change (∫ x, 2 * L * f x - g x) ≤ ∫ x, L ^ 2 * bit U x at h
  rw [integral_sub (hfi.const_mul _) hgi, integral_const_mul, integral_const_mul,
    hf', hg', bit_mass hmU] at h
  exact h

open MeasureTheory
open scoped ENNReal

def recurring (E : ℕ → Set ℝ) : Set ℝ := ⋂ N : ℕ, ⋃ i ≥ N, E i

theorem mem_recurring {E : ℕ → Set ℝ} {x : ℝ} :
    x ∈ recurring E ↔ ∃ᶠ i in atTop, x ∈ E i := by
  simp only [recurring, Set.mem_iInter, Set.mem_iUnion, exists_prop, frequently_atTop]

theorem measurable_recurring {E : ℕ → Set ℝ} (h : ∀ i, MeasurableSet (E i)) :
    MeasurableSet (recurring E) := MeasurableSet.iInter fun _ =>
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => h _

theorem recurring_mono {E F : ℕ → Set ℝ} (h : ∀ᶠ i in atTop, E i ⊆ F i) :
    recurring E ⊆ recurring F := by
  intro x hx
  rw [mem_recurring] at hx ⊢
  exact (hx.and_eventually h).mono fun _ hi => hi.2 hi.1

theorem recurring_subset {E : ℕ → Set ℝ} {K : Set ℝ} (h : ∀ᶠ i in atTop, E i ⊆ K) :
    recurring E ⊆ K := by
  intro x hx
  obtain ⟨_,hr,hk⟩ := ((mem_recurring.mp hx).and_eventually h).exists
  exact hk hr

theorem descending_lower {E : ℕ → Set ℝ} {K : Set ℝ} {c : ℝ≥0∞}
    (hm : ∀ i, MeasurableSet (E i)) (ha : Antitone E)
    (hK : volume K ≠ ⊤) (hs : ∀ᶠ i in atTop, E i ⊆ K)
    (hl : ∀ i, c ≤ volume (E i)) : c ≤ volume (⋂ i, E i) := by
  obtain ⟨i,hi⟩ := hs.exists
  rw [measure_iInter_of_ae_antitone (Eventually.of_forall fun x _ _ h =>
      show x ∈ _ → x ∈ _ from fun hx => ha h hx) (fun i => (hm i).nullMeasurableSet)
    ⟨i, measure_ne_top_of_subset hi hK⟩]
  exact le_iInf hl

end BeyondBox.BilliardLaw
