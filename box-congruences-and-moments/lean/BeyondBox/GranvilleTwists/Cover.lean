module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bounds from a finite union of geometric pieces
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A I : Type*}

/-- The cover need not be disjoint, and empty pieces cost nothing. -/
theorem card_cover (s : Finset A) (t : Finset I) (p : I → A → Prop) (V : I → ℝ)
    (h : ∀ x ∈ s, ∃ i ∈ t, p i x)
    (hv : ∀ i ∈ t, ((s.filter (p i)).card : ℝ) ≤ V i) :
    (s.card : ℝ) ≤ ∑ i ∈ t, V i := by
  have hsub : s ⊆ t.biUnion fun i ↦ s.filter (p i) := by
    intro x hx
    obtain ⟨i, hi, hp⟩ := h x hx
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hx, hp⟩⟩
  have hn := (card_le_card hsub).trans card_biUnion_le
  exact (show (s.card : ℝ) ≤ ∑ i ∈ t, ((s.filter (p i)).card : ℝ) from
    by exact_mod_cast hn).trans (sum_le_sum hv)

theorem card_cover_const (s : Finset A) (t : Finset I) (p : I → A → Prop) {C : ℝ}
    (h : ∀ x ∈ s, ∃ i ∈ t, p i x)
    (hv : ∀ i ∈ t, ((s.filter (p i)).card : ℝ) ≤ C) :
    (s.card : ℝ) ≤ t.card * C := by
  simpa [nsmul_eq_mul] using card_cover s t p (fun _ ↦ C) h hv

/-- A bounded set of residual points may be removed before applying the
estimate. -/
theorem card_cover_exception (s B : Finset A) (t : Finset I) (p : I → A → Prop) {C : ℝ}
    (h : ∀ x ∈ s, x ∈ B ∨ ∃ i ∈ t, p i x)
    (hv : ∀ i ∈ t, ((s.filter (p i)).card : ℝ) ≤ C) :
    (s.card : ℝ) ≤ B.card + t.card * C := by
  have h' : ((s \ B).card : ℝ) ≤ t.card * C := by
    refine card_cover_const _ t p ?_ ?_
    · intro x hx
      obtain ⟨hs, hB⟩ := mem_sdiff.mp hx
      exact (h x hs).resolve_left hB
    · intro i hi
      refine le_trans ?_ (hv i hi)
      exact_mod_cast card_le_card (filter_subset_filter (p i) sdiff_subset)
  have hsub : s ⊆ B ∪ (s \ B) := by
    intro x hx
    by_cases hb : x ∈ B
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hb⟩)
  have hh : s.card ≤ B.card + (s \ B).card := (card_le_card hsub).trans (card_union_le _ _)
  exact (show (s.card : ℝ) ≤ B.card + ((s \ B).card : ℝ) by exact_mod_cast hh).trans
    (add_le_add_right h' _)

end BeyondBox.GranvilleTwists
