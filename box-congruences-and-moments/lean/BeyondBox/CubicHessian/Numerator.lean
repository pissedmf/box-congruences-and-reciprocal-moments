module

public import BeyondBox.CubicHessian.Scale

/-!
# Polynomial numerator for the signed determinant
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open Icosahedron SquareAlgebra

structure Fraction (A : Type*) where
  den : A
  num : A × A × A

variable {A : Type*} [CommRing A]

def numerator (a b c w r s h : A) : A :=
  -(a*h^2 - b*s*h - c*r*h + w*r*s)

def sheet (d u v : A) : Fraction A :=
  let x := Rd d u v
  let y := Ru d u v
  let e := fun a b c r s => numerator a b c (Rvv d u v) r s (Rv d u v)
  ⟨(Rv d u v)^3, e (Rdd d u v) (Rdv d u v) (Rdv d u v) x x,
    e (Rdu d u v) (Rdv d u v) (Ruv d u v) x y,
    e (Ruu d u v) (Ruv d u v) (Ruv d u v) y y⟩

def diff (a b : Fraction A) : Fraction A :=
  ⟨a.den*b.den, b.den • a.num - a.den • b.num⟩

def combine (d u v : Fin 4 → A) : Fraction A :=
  let h := fun i => sheet (d i) (u i) (v i)
  diff (diff (h 0) (h 1)) (diff (h 2) (h 3))

def certificate (d u v : Fin 4 → A) : A :=
  (∏ i, d i * J (d i) (u i)) * det (combine d u v).num

variable {K : Type*} [Field K]

def Represents (f : Fraction K) (H : K × K × K) := f.den ≠ 0 ∧ f.num = f.den • H

private theorem entry_eq (a b c w r s h : K) (hh : h ≠ 0) :
    numerator a b c w r s h = h^3 * entry a b c w (-r/h) (-s/h) h := by
  unfold numerator entry
  field_simp
  ring

theorem sheet_rep {d u v : K} (h : Rv d u v ≠ 0) :
    Represents (sheet d u v) (hessian d u v) := by
  refine ⟨pow_ne_zero 3 h, ?_⟩
  simp only [sheet,hessian,gradient,entry_eq _ _ _ _ _ _ _ h]
  rfl

theorem Represents.diff {a b : Fraction K} {x y : K × K × K}
    (ha : Represents a x) (hb : Represents b y) :
    Represents (CubicHessian.diff a b) (x-y) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [CubicHessian.diff, ha.2,hb.2, smul_sub,smul_smul,mul_comm b.den]

def phase (d u v : Fin 4 → K) : K × K × K :=
  let h := fun i => hessian (d i) (u i) (v i)
  h 0 - h 1 - h 2 + h 3

theorem certificate_iff {d u v : Fin 4 → K} (h : ∀ i, Rv (d i) (u i) (v i) ≠ 0) :
    certificate d u v ≠ 0 ↔
      (∀ i, d i * J (d i) (u i) ≠ 0) ∧ det (phase d u v) ≠ 0 := by
  have he : Represents (combine d u v) (phase d u v) := by
    unfold phase
    dsimp only
    rw [show ∀ x y z : K × K × K, x-y+z = x-(y-z) by intros; abel]
    exact ((sheet_rep (h 0)).diff (sheet_rep (h 1))).diff
      ((sheet_rep (h 2)).diff (sheet_rep (h 3)))
  simp only [certificate,mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const, he.2,
    scale_det]
  rw [and_iff_right (pow_ne_zero 2 he.1)]

end BeyondBox.CubicHessian
