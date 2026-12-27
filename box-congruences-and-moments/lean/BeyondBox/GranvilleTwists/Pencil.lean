module

public import BeyondBox.GranvilleTwists.Symmetric
public import BeyondBox.GranvilleTwists.FieldTransfer
public import BeyondBox.GranvilleTwists.Local

/-!
# A degree-two pencil and the quadratic field main term
-/

@[expose] public section

noncomputable section

open Polynomial OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- The only squarefree label giving a split algebra is `1`. -/
theorem nonsplit {d : ℤ} (hd : Squarefree d) (h : d ≠ 1) :
    Fact (∀ r : ℚ, r^2 ≠ (d:ℚ) + 0*r) := by
  refine ⟨fun r hr ↦ h (Rat.sq_mul_squarefree_unique hd squarefree_one 1 r one_ne_zero ?_)⟩
  simp [hr]

theorem labels_unique {d e : ℤ} (hd : Squarefree d) (he : Squarefree e) :
    Nonempty (Quad d ≃ₐ[ℚ] Quad e) ↔ d = e :=
  QuadraticAlgebra.Rat.nonempty_algEquiv_iff hd he

/-- A nonrational point above an affine rational parameter in the
standard basis of the quadratic algebra. -/
def NewFibre (f : ℤ[X]) (d : ℤ) : Prop :=
  ∃ x : ℚ, ∃ y : Quad d, y.im ≠ 0 ∧
    y^2 = algebraMap ℚ (Quad d) ((rationalForm f).eval x)

/-- The imaginary coefficient of the square forces the real coordinate
to vanish. This proves the affine equivalence in both directions. -/
theorem new_fibre (f : ℤ[X]) (d : ℤ) :
    RationalSol f d ↔ Squarefree d ∧ NewFibre f d := by
  constructor
  · rintro ⟨hd, x, y, hy, he⟩
    refine ⟨hd,x,⟨0,y⟩,hy,?_⟩
    ext
    · simp [sq, rationalForm, ← he]
      ring
    · simp [sq]
  · rintro ⟨hd,x,y,hy,he⟩
    exact ⟨hd,x,y.im,hy,rational_square hy he⟩

variable {A : Type*} {P : PicardData A} {D : A → ℤ} {f : ℤ[X]}

/-- Identification of the affine fibres with the equation in the
quadratic algebra and the finite set above infinity. -/
structure PencilModel (P : PicardData A) (D : A → ℤ) (i : P.Pencil) (f : ℤ[X]) where
  valid : ∀ x, Squarefree (D x) ∧ D x ≠ 1
  infinity : Set A
  finite : infinity.Finite
  chart : ∀ x ∈ P.fibers i, x ∉ infinity → NewFibre f (D x)
  lift : ∀ d, Squarefree d → d ≠ 1 → NewFibre f d → ∃ x ∈ P.fibers i, D x = d

theorem pencil_fields (S : SymmetricData P D) (V : TruncatedHeightInequality)
    {i : P.Pencil} (M : PencilModel P D i f) {a c d : ℝ} (ha : 0 < a)
    (h₁ : MainTerm (count (RationalSol f) (fun e ↦ e ≡ 1 [ZMOD 4])) c a)
    (h₂ : MainTerm (count (RationalSol f) (fun e ↦ ¬ e ≡ 1 [ZMOD 4])) d a) :
    MainTerm (fields (Set.range D)) (c+(4:ℝ)^(-a)*d) a := by
  let U := {e | RationalSol f e}
  have h : MainTerm (fields U) (c+(4:ℝ)^(-a)*d) a := fields_main h₁ h₂
  have E := (S.off_pencil V).union
    (CountBound.finite ((M.finite.image D).insert (1:ℤ)))
  refine fields_transfer h ha E ?_ ?_
  · rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ P.fibers i
    · by_cases hi : x ∈ M.infinity
      · exact Or.inr (Or.inr (Set.mem_insert_of_mem _ ⟨x,hi,rfl⟩))
      · exact Or.inl ((new_fibre _ _).mpr ⟨(M.valid x).1,M.chart x hx hi⟩)
    · have ho : x ∈ P.outside := fun j ↦ by rw [P.unique j i]; exact hx
      exact Or.inr (Or.inl ⟨x,ho,rfl⟩)
  · intro e he
    obtain ⟨hs,hnew⟩ := (new_fibre f e).mp he
    by_cases h : e = 1
    · exact Or.inr (Or.inr (Set.mem_insert_iff.mpr (Or.inl h)))
    · obtain ⟨x,-,hx⟩ := M.lift e hs h hnew
      exact Or.inl ⟨x,hx⟩

end BeyondBox.GranvilleTwists
