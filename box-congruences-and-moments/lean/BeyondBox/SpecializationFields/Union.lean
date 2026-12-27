module

public import BeyondBox.SpecializationFields.Power

/-!
# A finite union of specialization sets
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.SpecializationFields

/-- Bound with some strictly smaller exponent. -/
def Saving (a : ℝ) (f : ℝ → ℝ) := ∃ e < a, Upper f e

variable {f g : ℝ → ℝ} {a : ℝ} {ι κ : Type*}

theorem Saving.mono (hf : Saving a f) (h : ∀ᶠ X in atTop, g X ≤ f X) : Saving a g := by
  obtain ⟨e,he,hf⟩ := hf
  exact ⟨e,he,hf.mono h⟩

theorem Saving.add (hf : Saving a f) (hg : Saving a g) :
    Saving a (fun X => f X + g X) := by
  obtain ⟨e,he,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  exact ⟨max e d,max_lt he hd,(hf.weaken (le_max_left _ _)).add
    (hg.weaken (le_max_right _ _))⟩

theorem Saving.zero (a : ℝ) : Saving a (fun _ => 0) :=
  ⟨a-1, by linarith, 0, le_rfl, Eventually.of_forall fun _ => by simp⟩

theorem Saving.sum (s : Finset ι) (h : ι → ℝ → ℝ) (hs : ∀ i ∈ s, Saving a (h i)) :
    Saving a (fun X => ∑ i ∈ s, h i X) := by
  induction s using Finset.induction_on with
  | empty => simpa using Saving.zero a
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hs i (mem_insert_self _ _)).add (ih fun j hj => hs j (mem_insert_of_mem hj))

def fieldsUnion (s : Finset ι) (F : ι → ℝ → Finset κ) (X : ℝ) :=
  s.biUnion fun i => F i X

/-- Pairwise power-saving intersections suffice for the finite union. -/
theorem union_representatives (s : Finset ι) (F : ι → ℝ → Finset κ) (c : ι → ℝ)
    (main : ∀ i ∈ s, Saving a (fun X => |((F i X).card : ℝ) - c i * X ^ a|))
    (pairs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Saving a (fun X => (F i X ∩ F j X).card)) :
    Saving a (fun X => |((fieldsUnion s F X).card : ℝ) - (∑ i ∈ s, c i) * X ^ a|) := by
  induction s using Finset.induction_on with
  | empty => simpa [fieldsUnion] using Saving.zero a
  | @insert i s hi ih =>
    have h₁ := main i (mem_insert_self _ _)
    have h₂ := ih (fun j hj => main j (mem_insert_of_mem hj))
      fun j hj k hk => pairs j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have h₃ := Saving.sum s (fun j X => ((F i X ∩ F j X).card : ℝ))
      fun j hj => pairs i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun he => hi (he.symm ▸ hj))
    apply ((h₁.add h₂).add h₃).mono
    apply Eventually.of_forall
    intro X
    let U := fieldsUnion s F X
    have hsub : F i X ∩ U ⊆ s.biUnion (fun j => F i X ∩ F j X) := by
      intro k hk
      obtain ⟨hki,hk'⟩ := mem_inter.mp hk
      obtain ⟨j,hj,hkj⟩ := mem_biUnion.mp hk'
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hki,hkj⟩⟩
    have hI := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hsub).trans card_biUnion_le)
    rw [Nat.cast_sum] at hI
    have he := congrArg (fun n : ℕ => (n : ℝ)) (card_union_add_card_inter (F i X) U)
    push_cast at he
    rw [show fieldsUnion (insert i s) F X = F i X ∪ U from biUnion_insert, sum_insert hi, add_mul]
    have ht := abs_le.mp (le_refl |((F i X).card : ℝ) - c i * X ^ a|)
    have hu := abs_le.mp (le_refl |(U.card : ℝ) - (∑ j ∈ s, c j) * X ^ a|)
    apply abs_le.mpr
    constructor <;> linarith only [he,hI,ht.1,ht.2,hu.1,hu.2,
      Nat.cast_nonneg (α := ℝ) (F i X ∩ U).card]

/-- One representative for each equivalence class of minimal genus.
The remaining members either duplicate an entire set or have smaller exponent. -/
theorem union_minimal_genus (s reps : Finset ι) (sub : reps ⊆ s)
    (F : ι → ℝ → Finset κ) (c : ι → ℝ)
    (main : ∀ i ∈ reps, ∃ e < a, Expansion (fun X => (F i X).card) (c i) a e)
    (pairs : ∀ i ∈ reps, ∀ j ∈ reps, i ≠ j →
      Saving a (fun X => (F i X ∩ F j X).card))
    (rest : ∀ i ∈ s, (∃ j ∈ reps, ∀ X, F i X = F j X) ∨
      ∃ b < a, ∃ d : ℝ, 0 ≤ d ∧ ∃ e ≤ b, Expansion (fun X => (F i X).card) d b e) :
    ∃ e < a, Expansion (fun X => (fieldsUnion s F X).card) (∑ i ∈ reps, c i) a e := by
  have h₁ := union_representatives reps F c (a := a) main pairs
  let D := fun i X => F i X \ fieldsUnion reps F X
  have h₂ : Saving a (fun X => ∑ i ∈ s, ((D i X).card : ℝ)) := by
    apply Saving.sum s (fun i X => ((D i X).card : ℝ))
    intro i hi
    rcases rest i hi with ⟨j,hj,he⟩|⟨b,hb,d,hd,e,he,hE⟩
    · apply (Saving.zero a).mono
      apply Eventually.of_forall
      intro X
      have hs : F i X ⊆ fieldsUnion reps F X := by
        rw [he X]
        exact fun k hk => mem_biUnion.mpr ⟨j,hj,hk⟩
      simp [D, sdiff_eq_empty_iff_subset.mpr hs]
    refine ⟨b,hb,(hE.upper he hd).mono ?_⟩
    exact Eventually.of_forall fun X => Nat.cast_le.mpr (card_le_card sdiff_subset)
  change Saving a (fun X => |((fieldsUnion s F X).card : ℝ) - (∑ i ∈ reps, c i) * X ^ a|)
  apply (h₁.add h₂).mono
  apply Eventually.of_forall
  intro X
  let V := fieldsUnion reps F X
  let U := fieldsUnion s F X
  have sub₁ : V ⊆ U := by
    intro k hk
    obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
    exact mem_biUnion.mpr ⟨i,sub hi,hk⟩
  have sub₂ : U ⊆ V ∪ s.biUnion (fun i => D i X) := by
    intro k hk
    by_cases h : k ∈ V
    · exact mem_union_left _ h
    obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hk,h⟩⟩)
  have h₃ := (Nat.cast_le (α := ℝ)).mpr (card_le_card sub₁)
  have h₄ := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub₂).trans
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_biUnion_le)))
  rw [Nat.cast_add,Nat.cast_sum] at h₄
  have h₅ := abs_le.mp (le_refl |(V.card : ℝ) - (∑ j ∈ reps, c j) * X ^ a|)
  apply abs_le.mpr
  constructor <;> linarith only [h₃,h₄,h₅.1,h₅.2]

end BeyondBox.SpecializationFields
