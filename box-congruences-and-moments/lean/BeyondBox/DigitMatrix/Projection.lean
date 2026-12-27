module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic

/-!
# Simultaneous independent coordinates for a flag
-/

@[expose] public section

noncomputable section

open Finset Module Submodule
open scoped Classical

namespace BeyondBox.DigitMatrix

/-- Finite induction for extending compatible choices along an ordered family. -/
theorem monotone_selection {I α : Type*} [Fintype I] [LinearOrder I]
    [Preorder α] [Nonempty α] (P : I → α → Prop)
    (start : ∀ i, ∃ x, P i x)
    (step : ∀ i j, i ≤ j → ∀ x, P i x → ∃ y, x ≤ y ∧ P j y) :
    ∃ X : I → α, Monotone X ∧ ∀ i, P i (X i) := by
  have aux (s : Finset I) :
      ∃ X : I → α, MonotoneOn X (s : Set I) ∧ ∀ i ∈ s, P i (X i) := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨Classical.arbitrary _, by simp [MonotoneOn]⟩
    | insert i t hlt ih =>
      obtain ⟨X, hX, hP⟩ := ih
      obtain ⟨y, hy, hpy⟩ : ∃ y, (∀ j ∈ t, X j ≤ y) ∧ P i y := by
        rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using start i
        let k := t.max' ht
        have hk : k ∈ t := max'_mem t ht
        obtain ⟨y, hxy, hpy⟩ := step k i (hlt k hk).le (X k) (hP k hk)
        exact ⟨y, fun j hj => (hX hj hk (le_max' _ _ hj)).trans hxy, hpy⟩
      refine ⟨Function.update X i y, ?_, ?_⟩
      · intro j hj k hk hjk
        change j ∈ insert i t at hj
        change k ∈ insert i t at hk
        rcases mem_insert.mp hj with rfl | hj'
        · rcases mem_insert.mp hk with rfl | hk
          · exact le_rfl
          · exact False.elim ((hlt _ hk).not_ge hjk)
        rw [Function.update_of_ne (hlt _ hj').ne]
        rcases mem_insert.mp hk with rfl | hk
        · rw [Function.update_self]
          exact hy _ hj'
        rw [Function.update_of_ne (hlt _ hk).ne]
        exact hX hj' hk hjk
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj'
        · simpa using hpy
        rw [Function.update_of_ne (hlt _ hj').ne]
        exact hP _ hj'
  obtain ⟨X, hX, hP⟩ := aux univ
  exact ⟨X, fun _ _ h => hX (mem_univ _) (mem_univ _) h, fun i => hP i (mem_univ i)⟩

variable {m : ℕ}

/-- Coordinates as linear functionals restricted to a subspace. -/
def coord (H : Submodule ℝ (Fin m → ℝ)) (i : Fin m) : Dual ℝ H :=
  (LinearMap.proj i).comp H.subtype

private theorem extend_coords (H : Submodule ℝ (Fin m → ℝ)) (s : Finset (Fin m))
    (hs : LinearIndepOn ℝ (coord H) (s : Set (Fin m))) :
    ∃ t : Finset (Fin m), s ⊆ t ∧ LinearIndepOn ℝ (coord H) (t : Set (Fin m)) ∧
      span ℝ (coord H '' (t : Set (Fin m))) = ⊤ := by
  obtain ⟨t, -, hst, hsp, hli⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  refine ⟨t.toFinset, ?_, by simpa using hli, ?_⟩
  · exact fun i hi => Set.mem_toFinset.mpr (hst hi)
  rw [Set.coe_toFinset]
  have hall : span ℝ (coord H '' Set.univ) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    obtain ⟨i, hi⟩ : ∃ i, z.val i ≠ 0 := by
      by_contra! h
      exact hz (Subtype.ext (funext h))
    exact ⟨coord H i, ⟨i, Set.mem_univ i, rfl⟩, hi⟩
  exact top_unique (hall ▸ span_le.mpr hsp)

private theorem separates (H : Submodule ℝ (Fin m → ℝ)) (s : Finset (Fin m))
    (hs : LinearIndepOn ℝ (coord H) (s : Set (Fin m)))
    (hsp : span ℝ (coord H '' (s : Set (Fin m))) = ⊤) :
    s.card = finrank ℝ H ∧
      ∀ x ∈ H, ∀ y ∈ H, (∀ i ∈ s, x i = y i) → x = y := by
  constructor
  · let T : ↥s → Dual ℝ H := fun i => coord H i
    have hT : Set.range T = coord H '' (s : Set (Fin m)) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.property, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have h := finrank_span_eq_card (show LinearIndependent ℝ T from hs)
    rw [hT, hsp, finrank_top, Subspace.dual_finrank_eq, Fintype.card_coe] at h
    exact h.symm
  intro x hx y hy hxy
  funext i
  have hi : coord H i ∈ span ℝ (coord H '' (s : Set (Fin m))) := hsp.symm ▸ mem_top
  change coord H i ⟨x, hx⟩ = coord H i ⟨y, hy⟩
  generalize coord H i = f at hi ⊢
  induction hi using span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    exact hxy j hj
  | zero => rfl
  | add z w _ _ hz hw => simp [hz, hw]
  | smul a z _ hz => simp [hz]

/-- A coordinate projection on exactly the dimension of the subspace separates its points. -/
theorem exists_projection (H : Submodule ℝ (Fin m → ℝ)) :
    ∃ s : Finset (Fin m), s.card = finrank ℝ H ∧
      ∀ x ∈ H, ∀ y ∈ H, (∀ i ∈ s, x i = y i) → x = y := by
  obtain ⟨s, -, hs, hsp⟩ := extend_coords H ∅ (by simp)
  exact ⟨s, separates H s hs hsp⟩

/-- Coordinates for every space can be chosen in a single nested sequence. -/
theorem nested_projection {n : ℕ} (H : Fin n → Submodule ℝ (Fin m → ℝ)) (hH : Monotone H) :
    ∃ S : Fin n → Finset (Fin m), Monotone S ∧ ∀ k, (S k).card = finrank ℝ (H k) ∧
      ∀ x ∈ H k, ∀ y ∈ H k, (∀ i ∈ S k, x i = y i) → x = y := by
  let P (k : Fin n) (s : Finset (Fin m)) :=
    LinearIndepOn ℝ (coord (H k)) (s : Set (Fin m)) ∧
      span ℝ (coord (H k) '' (s : Set (Fin m))) = ⊤
  obtain ⟨S, hS, hP⟩ : ∃ S : Fin n → Finset (Fin m), Monotone S ∧ ∀ i, P i (S i) := by
    apply monotone_selection
    · intro k
      obtain ⟨s, -, hs⟩ := extend_coords (H k) ∅ (by simp)
      exact ⟨s, hs⟩
    intro i j hij s hs
    apply extend_coords
    exact LinearIndepOn.of_comp (Submodule.inclusion (hH hij)).dualMap hs.1
  exact ⟨S, hS, fun i => separates _ _ (hP i).1 (hP i).2⟩

end BeyondBox.DigitMatrix
