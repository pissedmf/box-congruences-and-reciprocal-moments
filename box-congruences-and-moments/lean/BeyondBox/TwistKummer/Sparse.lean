module

public import BeyondBox.TwistKummer.Supported
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Counting regions with bounded multiplicity over images
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics Real
open scoped Classical

namespace BeyondBox.TwistKummer

variable {V D J : Type*} {read : V → D} {allow : ℝ → V → Prop}
  {ρ : ℝ} {U W : Set V}

/-- A bound for the number of distinct labels represented in a region U
at logarithmic budget B. The estimate holds on every finite subfamily. -/
def Sparse (read : V → D) (allow : ℝ → V → Prop) (ρ : ℝ) (U : Set V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 ≤ B → ∀ s : Finset V,
    (∀ p ∈ s, p ∈ U ∧ allow B p) → ((s.image read).card : ℝ) ≤ C * exp (ρ*B)

namespace Sparse

theorem empty : Sparse read allow ρ ∅ := by
  refine ⟨1, one_pos, ?_⟩
  intro B _ s hs
  have h : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ (hs p hp).1
  rw [h, image_empty, card_empty, Nat.cast_zero]
  positivity

theorem mono (h : Sparse read allow ρ U) (hi : W ⊆ U) : Sparse read allow ρ W := by
  obtain ⟨C, hc, hb⟩ := h
  exact ⟨C, hc, fun B hB s hs ↦ hb B hB s fun x hx ↦ ⟨hi (hs x hx).1, (hs x hx).2⟩⟩

theorem union (h : Sparse read allow ρ U) (h' : Sparse read allow ρ W) :
    Sparse read allow ρ (U ∪ W) := by
  obtain ⟨C, hc, ha⟩ := h
  obtain ⟨E, he, hb⟩ := h'
  refine ⟨C+E, add_pos hc he, ?_⟩
  intro B hB s hs
  let a := s.filter (· ∈ U)
  let b := s.filter (· ∈ W)
  have hsub : s ⊆ a ∪ b := by
    intro p hp
    rcases (hs p hp).1 with hu | hw
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hu⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, hw⟩)
  have hh := card_le_card (image_subset_image (f := read) hsub)
  rw [image_union] at hh
  have hcard : (s.image read).card ≤ (a.image read).card + (b.image read).card :=
    hh.trans (card_union_le _ _)
  rw [add_mul]
  refine le_trans (by exact_mod_cast hcard :
    ((s.image read).card : ℝ) ≤ (a.image read).card + ((b.image read).card : ℝ)) ?_
  apply add_le_add
  · exact ha B hB a fun p hp ↦ ⟨(mem_filter.mp hp).2, (hs p (mem_filter.mp hp).1).2⟩
  · exact hb B hB b fun p hp ↦ ⟨(mem_filter.mp hp).2, (hs p (mem_filter.mp hp).1).2⟩

theorem family {u : Finset J} {L : J → Set V} (h : ∀ j ∈ u, Sparse read allow ρ (L j)) :
    Sparse read allow ρ {p | ∃ j ∈ u, p ∈ L j} := by
  induction u using Finset.induction_on with
  | empty => simpa using (empty (read := read) (allow := allow) (ρ := ρ))
  | @insert j u _ ih =>
    have hrest := ih fun k hk ↦ h k (mem_insert_of_mem hk)
    apply ((h j (mem_insert_self _ _)).union hrest).mono
    rintro p ⟨k, hk, ht⟩
    rcases mem_insert.mp hk with rfl | h'
    · exact Or.inl ht
    · exact Or.inr ⟨k, h', ht⟩

/-- Transfer a counting estimate through a relation with finitely many
labels per parameter. Only one witness per label is chosen. -/
theorem via {T K : Type*} [Fintype K] [Nonempty K]
    {base : ℝ → T → Prop} {A : Set T} (h : Sparse id base ρ A)
    (tag : V → K) (R : V → T → Prop)
    (lift : ∀ B, 0 ≤ B → ∀ p ∈ U, allow B p → ∃ t ∈ A, base B t ∧ R p t)
    (recover : ∀ p q t, R p t → R q t → tag p = tag q → read p = read q) :
    Sparse read allow ρ U := by
  obtain ⟨C, hc, ha⟩ := h
  have hk : 0 < Fintype.card K := Fintype.card_pos
  refine ⟨C * Fintype.card K, by positivity, ?_⟩
  intro B hB s hs
  let D' := ↥(s.image read)
  have rep (d : D') : ∃ p ∈ s, read p = d.val := mem_image.mp d.property
  let p (d : D') := (rep d).choose
  have hp (d : D') : p d ∈ s ∧ read (p d) = d.val := (rep d).choose_spec
  have fiber (d : D') := lift B hB (p d) (hs _ (hp d).1).1 (hs _ (hp d).1).2
  let t (d : D') := (fiber d).choose
  have ht (d : D') : t d ∈ A ∧ base B (t d) ∧ R (p d) (t d) := (fiber d).choose_spec
  let u := (s.image read).attach.image t
  have hi : (s.image read).card ≤ (u ×ˢ (univ : Finset K)).card := by
    rw [← card_attach]
    apply card_le_card_of_injOn (fun d : D' ↦ (t d, tag (p d)))
    · exact fun d hd ↦ mem_product.mpr ⟨mem_image_of_mem _ hd, mem_univ _⟩
    · intro d _ e _ hde
      obtain ⟨ht', hg⟩ := Prod.mk.inj hde
      have he := recover (p d) (p e) (t e) (ht' ▸ (ht d).2.2) (ht e).2.2 hg
      exact Subtype.ext ((hp d).2.symm.trans (he.trans (hp e).2))
  rw [card_product, card_univ] at hi
  have hu := ha B hB u (by
    intro x hx
    obtain ⟨d, _, rfl⟩ := mem_image.mp hx
    exact ⟨(ht d).1, (ht d).2.1⟩)
  rw [image_id] at hu
  calc
    _ ≤ (u.card : ℝ) * Fintype.card K := by exact_mod_cast hi
    _ ≤ _ := by
      rw [mul_right_comm C]
      exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

theorem finite (hρ : 0 ≤ ρ) (h : U.Finite) : Sparse id allow ρ U := by
  refine ⟨h.toFinset.card + 1, by positivity, ?_⟩
  intro B hB s hs
  rw [image_id]
  have he : (s.card : ℝ) ≤ h.toFinset.card := by
    exact_mod_cast card_le_card (show s ⊆ h.toFinset from
      fun p hp ↦ h.mem_toFinset.mpr (hs p hp).1)
  exact (he.trans (by linarith : (h.toFinset.card : ℝ) ≤ h.toFinset.card + 1)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp (mul_nonneg hρ hB)))

end Sparse

end BeyondBox.TwistKummer
