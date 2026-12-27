module

public import BeyondBox.GranvilleTwists.Presentation

/-!
# Canonical height dominance away from an effective divisor
-/

@[expose] public section

noncomputable section

open Finset OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A : Type*}

/-- The data from Kodaira's lemma and the height machine on a fixed
model with big canonical class. Here `B` is the support of the
effective part in a decomposition of a multiple of the canonical class.
The proper-locus predicate concerns containment in a geometric closed
subset, evaluated on the rational locus `A`. -/
structure CanonicalDominance (proper : Set A → Prop) (K H : A → ℝ) where
  multiple : ℕ
  positive : 0 < multiple
  B : Set A
  support : proper B
  effective : A → ℝ
  comparison : ∃ C : ℝ, ∀ x, H x + effective x ≤ (multiple:ℝ)*K x + C
  outside : ∃ C : ℝ, ∀ x ∉ B, -C ≤ effective x
  union : ∀ E F, proper E → proper F → proper (E ∪ F)
  adjoin : ∀ E F, proper E → Set.Finite F → proper (E ∪ F)
  northcott : ∀ L : ℝ, {x | H x ≤ L}.Finite

variable {proper : Set A → Prop} {K H : A → ℝ}

/-- The empty-boundary argument used at the fixed cover. Only one
choice of epsilon, made from the canonical multiple, is needed. -/
theorem HeightModel.nondense (M : HeightModel Set.univ proper K H (fun _ ↦ ∅))
    (D : CanonicalDominance proper K H) (v : TruncatedHeightInequality) :
    proper Set.univ := by
  let m := D.multiple
  have hm : 0 < m := D.positive
  let ε := 1/(2*(m:ℚ))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨E,hE,C,h⟩ := M.inequality v ε he
  obtain ⟨J,hJ⟩ := D.comparison
  obtain ⟨R,hR⟩ := D.outside
  have heq : (m:ℝ)*(ε:ℝ) = 1/2 := by
    unfold ε
    push_cast
    field_simp
  let L := 2*((m:ℝ)*C+J+R)
  have hh : E ∪ D.B ∪ {x | H x ≤ L} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ E ∪ D.B
    · exact Or.inl hx
    have h₁ := h x ⟨Set.mem_univ _,fun he ↦ hx (Or.inl he)⟩
    rw [sum_empty,zero_add] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m)
    rw [mul_add,← mul_assoc,heq] at h₂
    have h₃ : H x + D.effective x ≤ (m:ℝ)*K x + J := hJ x
    right
    change H x ≤ 2*((m:ℝ)*C+J+R)
    linarith only [h₂,h₃,hR x (fun hb ↦ hx (Or.inr hb))]
  rw [← hh]
  exact D.adjoin _ _ (D.union E D.B hE D.support) (D.northcott L)

end BeyondBox.GranvilleTwists
