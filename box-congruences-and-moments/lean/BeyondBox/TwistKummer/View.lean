module

public import BeyondBox.TwistKummer.Clear
public import Mathlib.Data.Fintype.BigOperators

/-!
# Fiber products with a shared first coordinate
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistKummer

variable {f : ℚ → ℚ} {I : Type*}

/-- A point of the ambient fiber product over x₁. -/
@[ext] structure View (f : ℚ → ℚ) (I : Type*) where
  anchor : ℚ
  face : I → Kummer f
  shared : ∀ i, (face i).u = anchor

def Points.view (P : Points f I) : View f I :=
  ⟨P.x none, P.project, fun _ ↦ rfl⟩

def View.x (p : View f I) : Option I → ℚ
  | none => p.anchor
  | some i => (p.face i).v

def View.z (p : View f I) (i : I) : ℚ := (p.face i).z

theorem View.equation (p : View f I) (i : I) :
    p.z i ^ 2 = f (p.x none) * f (p.x (some i)) := by
  simpa only [View.x, View.z, p.shared] using (p.face i).equation

theorem View.first_ne [Nonempty I] (p : View f I) : f (p.x none) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact left_ne_zero_of_mul ((p.equation i) ▸
    (show p.z i ^ 2 ≠ 0 from pow_ne_zero 2 (p.face i).nz))

theorem Points.view_x (P : Points f I) : P.view.x = P.x := by
  funext i
  cases i <;> rfl

/-- A nonvertical, nonhorizontal component. -/
structure Curve (f : ℚ → ℚ) where
  points : Set (Kummer f)
  left : ∀ x, {p | p ∈ points ∧ p.u = x}.Finite
  right : ∀ x, {p | p ∈ points ∧ p.v = x}.Finite

def Fiber (A : I → Curve f) : Set (View f I) :=
  {p | ∀ i, p.face i ∈ (A i).points}

/-- Over finitely many bad base values there are only finitely many
possible tuples, before choosing a common sign. -/
theorem finite_over [Fintype I] (A : I → Curve f) (s : Finset ℚ) :
    {p ∈ Fiber A | p.anchor ∈ s}.Finite := by
  let u (i : I) (x : ℚ) := ((A i).left x).toFinset
  let v (x : ℚ) := Fintype.piFinset fun i : I ↦ u i x
  let t := s ×ˢ s.biUnion v
  let code (p : View f I) := (p.anchor, p.face)
  have hi : Function.Injective code :=
    fun _ _ h ↦ View.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  refine Set.Finite.of_finite_image ?_ hi.injOn
  refine t.finite_toSet.subset ?_
  rintro _ ⟨p, ⟨hp, hx⟩, rfl⟩
  refine mem_product.mpr ⟨hx, mem_biUnion.mpr ⟨p.anchor, hx, ?_⟩⟩
  exact Fintype.mem_piFinset.mpr fun i ↦
    ((A i).left p.anchor).mem_toFinset.mpr ⟨hp i, p.shared i⟩

/-- Rational parametrization of a genus-zero component on its common
regular open. The point at infinity may be omitted. -/
structure Parametrization (f : ℚ → ℚ) (I : Type*) where
  x : Option I → RationalMap
  z : I → RationalMap
  coprime : ∀ i, IsCoprime (x i).num (x i).den
  degrees : ∀ i, 0 < (x i).degree
  generic : ∀ᶠ t in cofinite, ∃ p : View f I,
    (∀ i, (x i).At t (p.x i)) ∧ (∀ i, (z i).At t (p.z i))

def Parametrization.Hits (R : Parametrization f I) (p : View f I) : Prop :=
  ∃ t : ℚ, (∀ i, (R.x i).At t (p.x i)) ∧ (∀ i, (R.z i).At t (p.z i))

end BeyondBox.TwistKummer
