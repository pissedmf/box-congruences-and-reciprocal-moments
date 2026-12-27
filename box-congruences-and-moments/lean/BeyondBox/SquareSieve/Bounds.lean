module

public import BeyondBox.SquareSieve.Actual
public import BeyondBox.SquareSieve.Relative
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Data.Set.Card

/-!
# Counting actual fields and discriminants using Hermite finiteness
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

/-- The count of all regular icosahedral fields includes nonreal fields. -/
def Regular (E : QField) : Prop :=
  NumberField E ∧ IsGalois ℚ E ∧ Nonempty ((E ≃ₐ[ℚ] E) ≃* A5)

/-- A normal subfield occurs only once up to Q-isomorphism. -/
theorem normal_unique {E F : QField} [IsGalois ℚ E] [IsGalois ℚ F]
    (e : E ≃ₐ[ℚ] F) : E = F := by
  have aux {A B : QField} [IsGalois ℚ A] (i : A ≃ₐ[ℚ] B) : B ≤ A := by
    have h := (IntermediateField.normal_iff_forall_fieldRange_le (K := A)).mp
      (inferInstance : Normal ℚ A) (B.val.comp i.toAlgHom)
    intro x hx
    obtain ⟨y,hy⟩ := i.surjective (⟨x,hx⟩ : B)
    exact h ⟨y,congrArg Subtype.val hy⟩
  exact le_antisymm (aux e.symm) (aux e)

/-- Hermite's theorem for the exact height function used here. -/
theorem finite_fields (P : QField → Prop) (hP : ∀ E, P E → NumberField E) (X : ℝ) :
    {E : QField | P E ∧ (absoluteDisc E : ℝ) ≤ X}.Finite := by
  have h := (NumberField.finite_of_discr_bdd ClosureQ ⌈X⌉₊).image Subtype.val
  refine h.subset ?_
  rintro E ⟨he,hx⟩
  have : NumberField E := hP E he
  refine ⟨⟨E,inferInstance⟩,?_,rfl⟩
  have hn : absoluteDisc E ≤ ⌈X⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil X)
  rw [absoluteDisc_eq] at hn
  change |NumberField.discr E| ≤ (⌈X⌉₊ : ℤ)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn

def Lower (N : ℝ → ℕ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, A * X ^ (b - ε) ≤ N X

def counting {α : Type*} (P : α → Prop) (height : α → ℝ) (X : ℝ) : ℕ :=
  {x : α | P x ∧ height x ≤ X}.ncard

def discHeight (E : QField) : ℝ := absoluteDisc E

def NA5 := counting Regular discHeight

def quinticDiscs := counting GoodQuinticDisc (fun n => n)

def quadraticBases (v : PrimePlaces) (a : ℕ) := counting (GoodQuadratic v a) discHeight

def parametersUpTo (v : PrimePlaces) (a : ℕ) := counting (Parameter v a) (fun n => n)

variable {α : Type*} {P : α → Prop} {height : α → ℝ} {b : ℝ}

theorem Supply.lower (h : Supply P height b)
    (hf : ∀ X : ℝ, {x | P x ∧ height x ≤ X}.Finite) :
    Lower (counting P height) b := by
  intro ε he
  obtain ⟨A,hA,hs⟩ := h ε he
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with X hX
  obtain ⟨s,hs',hc⟩ := hX
  refine hc.trans ?_
  unfold counting
  rw [← Set.ncard_coe_finset]
  exact_mod_cast Set.ncard_le_ncard (show (s : Set α) ⊆ {x | P x ∧ height x ≤ X}
    from fun x hx => hs' x hx) (hf X)

theorem Supply.lower_nat {P : ℕ → Prop} (h : Supply P (fun n => n) b) :
    Lower (counting P (fun n => n)) b := by
  apply h.lower
  intro X
  refine (Set.finite_Iic ⌈X⌉₊).subset ?_
  rintro n ⟨_,hx⟩
  exact Nat.cast_le.mp (hx.trans (Nat.le_ceil X))

theorem Supply.lower_field {P : QField → Prop} (h : Supply P discHeight b)
    (hf : ∀ E, P E → NumberField E) : Lower (counting P discHeight) b :=
  h.lower (finite_fields P hf)

theorem Supply.weaken {Q : α → Prop} (h : Supply P height b) (hPQ : ∀ x, P x → Q x) :
    Supply Q height b := by
  intro ε he
  obtain ⟨A,hA,hs⟩ := h ε he
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with X hX
  obtain ⟨s,hs',hc⟩ := hX
  exact ⟨s,fun x hx => ⟨hPQ x (hs' x hx).1,(hs' x hx).2⟩,hc⟩

end BeyondBox.SquareSieve
