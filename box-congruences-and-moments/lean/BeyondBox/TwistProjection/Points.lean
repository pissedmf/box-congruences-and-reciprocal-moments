module

public import BeyondBox.TwistKummer.Main
public import BeyondBox.TwistAsymptotic.Coefficient

/-!
# Geometric points for one-point height rows
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistProjection

open TwistAsymptotic TwistKummer.Geometric WeierstrassCurve.Affine

variable {A B : ℤ} {h : 4*A^3 + 27*B^2 ≠ 0} {d : ℕ} {x y : ℚ}

/-- Use the same integer index as the geometric evaluation. -/
abbrev On (A B : ℤ) (d : ℕ) (x y : ℚ) :=
  ((d : ℤ) : ℚ) * y^2 = TwistKummer.cubic A B x

theorem on_iff : On A B d x y ↔ (d : ℚ)*y^2 = cubic A B x := by
  simp only [On,TwistKummer.cubic,cubic,Int.cast_natCast]

/-- The rational twist subgroup inside the geometric elliptic curve,
its affine coordinate chart and the integral free coordinates supplied
by the Mordell--Weil theorem. Surjectivity of q is unnecessary. -/
structure Coordinates (h : 4*A^3 + 27*B^2 ≠ 0) (d : ℕ) where
  G : AddSubgroup (curve A B).Point
  x : G → ℚ
  contains : ∀ x y, On A B d x y → point h d x y ∈ G
  affine : ∀ P : G, P ≠ 0 → ∃ y, On A B d (x P) y ∧ point h d (x P) y = P.val
  I : Type
  q : G →+ I → ℤ
  torsion : ∀ P : G, q P = 0 → IsOfFinAddOrder P.val

namespace Coordinates

variable (D : Coordinates h d) {P Q : D.G}

def lift (e : On A B d x y) : D.G := ⟨point h d x y,D.contains x y e⟩

theorem lift_ne (e : On A B d x y) : D.lift e ≠ 0 := by
  intro he
  have h₀ : point h d x y = 0 := congrArg Subtype.val he
  rw [point_eq h e] at h₀
  exact Point.some_ne_zero _ h₀

theorem lift_x (e : On A B d x y) : D.x (D.lift e) = x := by
  obtain ⟨z,hz,he⟩ := D.affine _ (D.lift_ne e)
  change point h d _ _ = point h d _ _ at he
  rw [point_eq h hz,point_eq h e,Point.some.injEq] at he
  exact_mod_cast he.1

theorem lift_neg (e : On A B d x y) (e' : On A B d x (-y)) :
    D.lift e' = -D.lift e := Subtype.ext (point_neg h d x y)

theorem opposite (P : D.G) : D.x (-P) = D.x P := by
  by_cases hz : P = 0
  · rw [hz,neg_zero]
  obtain ⟨z,he,hy⟩ := D.affine P hz
  have he' : On A B d (D.x P) (-z) := by unfold On; rw [neg_sq]; exact he
  have hp : D.lift he' = -P := by rw [D.lift_neg he he',show D.lift he = P from Subtype.ext hy]
  exact (congrArg D.x hp.symm).trans (D.lift_x he')

theorem detects (hd : 0 < d) (hp : P ≠ 0) (hq : Q ≠ 0)
    (he : D.x P = D.x Q) : P = Q ∨ P = -Q := by
  obtain ⟨u,hu,ep⟩ := D.affine P hp
  obtain ⟨v,hv,eq⟩ := D.affine Q hq
  rw [he] at hu ep
  have hd' : ((d : ℤ) : ℚ) ≠ 0 := by positivity
  have e : u^2 = v^2 := mul_left_cancel₀ hd' (hu.trans hv.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl|he'
  · exact Or.inl (Subtype.ext (ep.symm.trans eq))
  rw [he',point_neg,eq] at ep
  exact Or.inr (Subtype.ext ep.symm)

def H (P : D.G) := if P = 0 then 0 else canonicalHeight A B d (D.x P)

/-- The standard multiplication law for the Neron--Tate height. -/
def Quadratic : Prop := ∀ n : ℕ, ∀ P : D.G, D.H (n • P) = (n : ℝ)^2*D.H P

theorem H_eq (hp : P ≠ 0) : D.H P = canonicalHeight A B d (D.x P) := ite_eq_right hp

theorem symmetric (P : D.G) : D.H (-P) = D.H P := by
  simp only [H,neg_eq_zero,D.opposite]

theorem nonzero_of_q (hp : D.q P ≠ 0) : P ≠ 0 := by
  intro he
  exact hp (he ▸ map_zero D.q)

theorem zero_height (hp : D.q P = 0) : D.H P = 0 := by
  by_cases hz : P = 0
  · simp [H,hz]
  obtain ⟨z,he,hy⟩ := D.affine P hz
  rw [D.H_eq hz]
  have ht := D.torsion P hp
  rw [← hy] at ht
  exact torsion_zero (y := z) h he ht

end Coordinates
end BeyondBox.TwistProjection
