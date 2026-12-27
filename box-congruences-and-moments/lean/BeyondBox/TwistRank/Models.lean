module

public import BeyondBox.TwistRank.Spectrum
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

/-!
# Algebraic certificates for independent odd maps
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.TwistRank

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ

def Cubic.form {R : Type*} [CommRing R] (f : Cubic) (A B : R) :=
  A^3 + f.a * A^2 * B + f.b * A * B^2 + f.c * B^3

def Cubic.inverse (f : Cubic) : Cubic := ⟨-f.a, f.b, -f.c⟩

theorem Cubic.inverse_form {R : Type*} [CommRing R] (f : Cubic) (A B : R) :
    f.inverse.form (-A) B = -f.form A B := by
  simp [inverse, form]
  ring

/-- Cleared polynomial equation for an odd map whose pullback of dx/y is
L dt/w. The signed numerator of the derivative is kept in the equation. -/
def sectionEquation (f : Cubic) (F A B L : ℚ[X]) : Prop :=
  f.form A B * B * L^2 = F * (derivative A * B - A * derivative B)^2

theorem image_point {K : Type*} [Field K] (f : Cubic) (F A B L J w : K)
    (hB : B ≠ 0) (hL : L ≠ 0) (hw : w^2 = F)
    (he : f.form A B * B * L^2 = F * J^2) :
    (w * J / (B^2 * L))^2 = f.form (A/B) 1 := by
  unfold Cubic.form at he ⊢
  field_simp
  rw [hw]
  linear_combination -he

structure SectionMap (f : Cubic) (F : ℚ[X]) where
  A : ℚ[X]
  B : ℚ[X]
  L : ℚ[X]
  degree : ℕ
  nonlinear : 2 ≤ degree
  coprime : IsCoprime A B
  degree_eq : max A.natDegree B.natDegree = degree
  equation : sectionEquation f F A B L

/-- The input from hyperelliptic geometry is the description by these
polynomials, after moving infinity off the branch locus. Independence is
linear independence of the pulled-back invariant differentials. -/
structure Model (f : Cubic) (r : ℕ) (positive : Bool) where
  shape : Shape r
  F : ℚ[X]
  degree : F.natDegree = 2 * shape.genus + 2
  simple : F.Separable
  sign : positive = true → ∃ t : ℚ, 0 < F.eval t
  maps : Fin r → SectionMap f F
  upper : ∀ i, (maps i).degree ≤ shape.degree
  attained : ∃ i, (maps i).degree = shape.degree
  independent : ∀ a : Fin r → ℚ,
    ∑ i, C (a i) * (maps i).L = 0 → ∀ i, a i = 0

def modelShape (f : Cubic) (r : ℕ) (pos : Bool) (t : Model f r pos) : Shape r := t.shape

theorem bezout_nat (F G u v : ℚ[X]) (n : ℕ) (hn : 0 < n) (h : u*F+v*G=n) :
    IsCoprime F G := by
  refine ⟨C ((n : ℚ)⁻¹)*u,C ((n : ℚ)⁻¹)*v,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,h,← map_natCast C n,← map_mul,
    inv_mul_cancel₀ (by positivity), map_one]

theorem sectionEquation.inverse {f : Cubic} {F A B L : ℚ[X]}
    (h : sectionEquation f F A B L) : sectionEquation f.inverse (-F) (-A) B L := by
  unfold sectionEquation at *
  rw [Cubic.inverse_form, map_neg]
  linear_combination -h

def SectionMap.inverse {f : Cubic} {F : ℚ[X]} (m : SectionMap f F) :
    SectionMap f.inverse (-F) where
  A := -m.A
  B := m.B
  L := m.L
  degree := m.degree
  nonlinear := m.nonlinear
  coprime := m.coprime.neg_left
  degree_eq := by simpa using m.degree_eq
  equation := m.equation.inverse

end BeyondBox.TwistRank
