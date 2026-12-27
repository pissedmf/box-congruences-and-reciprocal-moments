module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Linarith

/-!
# Counting signed kernels once without invariance of either cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- The finite family of symmetries needs only pointwise preservation of
the kernel and finite coincidence sets. -/
structure Symmetries (A G : Type*) (D : A → ℤ) where
  move : G → A → A
  preserve : ∀ g x, D (move g x) = D x
  coincidence : ∀ g h : G, g ≠ h → {x : A | move g x = move h x}.Finite

variable {A G : Type*} {D : A → ℤ} [Fintype G]

/-- A collision outside the family of symmetries. -/
def Symmetries.collision (M : Symmetries A G D) (z : A × A) : Prop :=
  D z.1 = D z.2 ∧ ∀ g, M.move g z.1 ≠ z.2

def Symmetries.pairs (M : Symmetries A G D) (s : Finset A) : Finset (A × A) :=
  (s ×ˢ s).filter M.collision

theorem Symmetries.regular (M : Symmetries A G D) :
    ∃ E : Finset A, ∀ x ∉ E, Function.Injective fun g ↦ M.move g x := by
  let B (g h : G) := {x | g ≠ h ∧ M.move g x = M.move h x}
  have hB : ∀ g h, (B g h).Finite := by
    intro g h
    by_cases gh : g = h
    · simp [B, gh]
    · exact (M.coincidence g h gh).subset fun _ hx ↦ hx.2
  have hU : (⋃ g, ⋃ h, B g h).Finite :=
    Set.finite_iUnion fun g ↦ Set.finite_iUnion fun h ↦ hB g h
  refine ⟨hU.toFinset, ?_⟩
  intro x hx g h eq
  by_contra gh
  exact hx (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr
    ⟨g, Set.mem_iUnion.mpr ⟨h, gh, eq⟩⟩))

private theorem lift_image (D : A → ℤ) (s : Finset A) :
    ∃ r : ↥(s.image D) → A, ∀ d, r d ∈ s ∧ D (r d) = d.val := by
  have h (d : ↥(s.image D)) : ∃ x ∈ s, D x = d.val := mem_image.mp d.property
  exact ⟨fun d ↦ (h d).choose, fun d ↦ (h d).choose_spec⟩

/-- Every regular signed kernel has at least one full orbit in the
uncut set. -/
theorem Symmetries.full (M : Symmetries A G D) (s E : Finset A)
    (hE : ∀ x ∉ E, Function.Injective fun g ↦ M.move g x)
    (hS : ∀ g x, x ∈ s → M.move g x ∈ s) :
    Fintype.card G * (s.image D).card ≤ s.card + Fintype.card G * E.card := by
  obtain ⟨r, hr⟩ := lift_image D (s \ E)
  have hreg : Fintype.card G * ((s \ E).image D).card ≤ s.card := by
    rw [← card_univ, ← card_attach (s := (s \ E).image D), ← card_product]
    apply card_le_card_of_injOn (fun z ↦ M.move z.1 (r z.2))
    · exact fun z _ ↦ hS z.1 _ (mem_sdiff.mp (hr z.2).1).1
    · rintro ⟨g, d⟩ _ ⟨h, e⟩ _ (heq : M.move g (r d) = M.move h (r e))
      have hd : d = e := Subtype.ext (by
        rw [← (hr d).2, ← (hr e).2, ← M.preserve g, heq, M.preserve])
      subst e
      exact Prod.ext (hE _ (mem_sdiff.mp (hr d).1).2 heq) rfl
  have h : (s.image D).card ≤ ((s \ E).image D).card + E.card := by
    refine le_trans (card_le_card (t := ((s \ E).image D ∪ E.image D)) ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    rw [← image_union, sdiff_union_self_eq_union]
    exact image_subset_image subset_union_left
  exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_add]; exact Nat.add_le_add_right hreg _)

/-- For small arguments we need only one representative per kernel.
Any uncovered element has a distinct ordered collision witnessing it. -/
theorem Symmetries.small (M : Symmetries A G D) (s : Finset A) :
    s.card ≤ Fintype.card G * (s.image D).card + (M.pairs s).card := by
  obtain ⟨r, hr⟩ := lift_image D s
  let t := (univ (α := G) ×ˢ (s.image D).attach).image fun z ↦ M.move z.1 (r z.2)
  have ht : t.card ≤ Fintype.card G * (s.image D).card :=
    card_image_le.trans (by rw [card_product, card_univ, card_attach])
  have hsub : s ⊆ t ∪ (M.pairs s).image Prod.snd := by
    intro x hx
    let d : ↥(s.image D) := ⟨D x, mem_image_of_mem D hx⟩
    by_cases h : ∃ g, M.move g (r d) = x
    · obtain ⟨g, hg⟩ := h
      exact mem_union_left _ (mem_image.mpr ⟨(g, d), by simp, hg⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨(r d, x), ?_, rfl⟩)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(hr d).1, hx⟩,
        (hr d).2, fun g hg ↦ h ⟨g, hg⟩⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ht card_image_le))

/-- One comparison for arbitrary subwindows and any deletion among the
arguments (e.g. the projective point at infinity). -/
theorem Symmetries.compare (M : Symmetries A G D) (s t u E B : Finset A)
    (hE : ∀ x ∉ E, Function.Injective fun g ↦ M.move g x)
    (hS : ∀ g x, x ∈ s → M.move g x ∈ s)
    (ht : t ⊆ s) (hu : u ⊆ s) (hB : s ⊆ u ∪ B) :
    Fintype.card G * (u.image D).card ≤ s.card + Fintype.card G * E.card ∧
    s.card ≤ Fintype.card G * (u.image D).card + Fintype.card G * B.card +
      (M.pairs t).card + (s \ t).card := by
  refine ⟨(Nat.mul_le_mul_left _ (card_le_card (image_subset_image hu))).trans
    (M.full s E hE hS), ?_⟩
  have h : (t.image D).card ≤ (u.image D).card + B.card := by
    refine (card_le_card (image_subset_image (ht.trans hB))).trans ?_
    rw [image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hs := Nat.add_le_add_right (Nat.mul_le_mul_left (Fintype.card G) h) (M.pairs t).card
  rw [mul_add] at hs
  simpa only [Nat.add_comm t.card, card_sdiff_add_card_eq_card ht] using
    Nat.add_le_add_right ((M.small t).trans hs) (s \ t).card

end BeyondBox.GranvilleTwists
