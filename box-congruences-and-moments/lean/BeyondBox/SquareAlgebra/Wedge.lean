module

public import BeyondBox.SquareAlgebra.LocalForms
public import BeyondBox.SquareAlgebra.Minor

/-!
# A nonzero logarithmic top wedge and regularity on both affine charts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Matrix Submodule

variable {s e : ℕ} {K : Type*} [Field K]

def wedge (z : Slot s → K) (a : Fin e → Slot s) (E : Fin e → Derivation ℤ K K) : K :=
  (Matrix.of (fun i j => forms z (a i) (E j))).det

/-- Regularity is tested on all local charts where the coordinate maps and
their logarithmic derivatives are defined. -/
def WedgeRegular (z : Slot s → K) (a : Fin e → Slot s) : Prop :=
  ∀ (A : Type) [CommRing A] (ι : A →+* K) (D : Fin e → Derivation ℤ A A)
    (E : Fin e → Derivation ℤ K K) (m : Fin s → K), IsUnit (243 : A) →
    (∀ j x, ι (D j x) = E j (ι x)) →
    (∀ i j, ChartImage ι (D j) (z (i,false)) (z (i,true)) (m i)) →
    ∃ r : A, ι r = (∏ i, m (a i).1) * wedge z a E

/-- Conditions on the determinant needed to apply a section-height bound. -/
structure TopWedge (z : Slot s → K) (a : Fin e → Slot s) : Prop where
  distinct : Function.Injective a
  top : span K (Set.range (forms z ∘ a)) = span K (Set.range (forms z))
  nonzero : ∃ E, wedge z a E ≠ 0
  regular : WedgeRegular z a

variable [CharZero K]

theorem wedge_regular {z : Slot s → K}
    (hf : ∀ i, F (z (i,false)) (z (i,true)) ≠ 0) (a : Fin e → Slot s) :
    WedgeRegular z a := by
  intro A _ ι D E m hp he hi
  have h (i j : Fin e) : ∃ r : A, ι r = m (a i).1 * forms z (a i) (E j) := by
    obtain ⟨x,y,hx,hy⟩ := integral_forms ι (D j) (E j) hp (he j) (hf (a i).1) (hi _ _)
    unfold forms
    split
    · exact ⟨y,hy⟩
    · exact ⟨x,hx⟩
  choose r hr using h
  have heq : ι.mapMatrix (Matrix.of r) = diagonal (fun i => m (a i).1) *
      Matrix.of (fun i j => forms z (a i) (E j)) := by
    ext i j
    rw [diagonal_mul]
    exact hr i j
  refine ⟨(Matrix.of r).det, ?_⟩
  rw [RingHom.map_det, heq, det_mul, det_diagonal]
  rfl

theorem top_wedge_of_independent {z : Slot s → K}
    (hf : ∀ i, F (z (i,false)) (z (i,true)) ≠ 0) {a : Fin e → Slot s}
    (ha : Function.Injective a) (hi : LinearIndependent K (forms z ∘ a))
    (hs : span K (Set.range (forms z ∘ a)) = span K (Set.range (forms z))) :
    TopWedge z a :=
  ⟨ha, hs, nonzero_minor hi, wedge_regular hf a⟩

end BeyondBox.SquareAlgebra
