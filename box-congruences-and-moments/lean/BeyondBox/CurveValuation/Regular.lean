module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

noncomputable section

section

/-!
# Division by a local coordinate at a smooth plane point
-/

open MvPolynomial
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F]

abbrev Plane (F : Type) [Field F] := MvPolynomial (Fin 2) F

theorem expand (x : Fin 2 → F) (P : Plane F) :
    ∃ A B : Plane F, P - C (eval x P) =
      (X 0 - C (x 0)) * A + (X 1 - C (x 1)) * B ∧
      eval x B = eval x (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,0,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨A,B,he,hb⟩ := hp
    obtain ⟨R,S,hf,hs⟩ := hq
    refine ⟨A+R,B+S,?_,by rw [map_add,hb,hs,map_add,map_add]⟩
    rw [map_add,map_add,show p + q - (C (eval x p) + C (eval x q)) =
      p - C (eval x p) + (q - C (eval x q)) by ring,he,hf]
    ring
  | mul_X p i h =>
    obtain ⟨A,B,he,hb⟩ := h
    have hm : p * X i - C (eval x (p*X i)) =
        ((X 0 - C (x 0)) * A + (X 1 - C (x 1)) * B) * X i +
        (X i - C (x i)) * C (eval x p) := by
      rw [← he,map_mul,eval_X,map_mul]
      ring
    have hcase : i = 0 ∨ i = 1 := by omega
    rcases hcase with rfl|rfl
    · refine ⟨A*X 0 + C (eval x p),B*X 0,hm.trans (by ring),?_⟩
      simp [hb,mul_comm]
    refine ⟨A*X 1,B*X 1 + C (eval x p),hm.trans (by ring),?_⟩
    simp [hb,mul_comm,add_comm]

structure Chart (F : Type) [Field F] where
  x : Fin 2 → F
  H : Plane F
  A : Plane F
  B : Plane F
  unit : eval x B ≠ 0
  identity : H = (X 0 - C (x 0)) * A + (X 1 - C (x 1)) * B

namespace Chart

variable (T : Chart F)

def divide (p : Plane F) : Plane F :=
  (expand T.x p).choose * T.B - (expand T.x p).choose_spec.choose * T.A

theorem formula {R : Type} [CommRing R] [Algebra F R] (f : Fin 2 → R)
    (hf : aeval f T.H = 0) {p : Plane F} (hp : eval T.x p = 0) :
    aeval f T.B * aeval f p =
      (f 0 - algebraMap F R (T.x 0)) * aeval f (T.divide p) := by
  have hv := (expand T.x p).choose_spec.choose_spec.1
  conv at hv => lhs; rw [hp,map_zero,sub_zero]
  simp only [T.identity,map_add,map_mul,map_sub,aeval_X,aeval_C] at hf
  conv => lhs; rw [hv]
  rw [divide]
  simp only [map_add,map_mul,map_sub,aeval_X,aeval_C]
  linear_combination aeval f (expand T.x p).choose_spec.choose * hf

end Chart

end BeyondBox.CurveValuation

end

section

/-!
# Cancelling a denominator at a smooth plane point
-/

open Polynomial
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F]

namespace Chart

variable (T : Chart F) (p : Fin 2 → F[X])

abbrev value (P : Plane F) := MvPolynomial.aeval p P

theorem at_zero (hx : ∀ i, (p i).eval 0 = T.x i) (P : Plane F) :
    (value p P).eval 0 = MvPolynomial.eval T.x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [value,algebraMap_eq]
  | add _ _ hp hq => rw [value,map_add,eval_add,map_add,hp,hq]
  | mul_X _ i hp =>
    rw [value,map_mul,eval_mul,MvPolynomial.aeval_X,hx,map_mul,MvPolynomial.eval_X,hp]

theorem horizontal_ne (hd : 0 < (p 0).natDegree) :
    p 0 - C (T.x 0) ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h,natDegree_C] at hd
  exact (lt_irrefl _) hd

def inverse (A B : Plane F) :=
    value p B ≠ 0 ∧ value p B * X = value p A

theorem regular (hx : ∀ i, (p i).eval 0 = T.x i) (hd : 0 < (p 0).natDegree)
    (hf : value p T.H = 0) (h : ∃ A B : Plane F, inverse p A B) :
    ∃ A B : Plane F, MvPolynomial.eval T.x B ≠ 0 ∧ value p B * X = value p A := by
  let d (B : Plane F) := rootMultiplicity 0 (value p B)
  obtain ⟨A,B,hb⟩ := h
  have hex : ∃ n, ∃ A B, inverse p A B ∧ d B = n := ⟨_,A,B,hb,rfl⟩
  obtain ⟨a,b,hi,hd'⟩ := Nat.find_spec hex
  by_cases hn : MvPolynomial.eval T.x b ≠ 0
  · exact ⟨a,b,hn,hi.2⟩
  have hz : MvPolynomial.eval T.x a = 0 := by
    rw [← T.at_zero p hx,← hi.2,eval_mul,eval_X,mul_zero]
  have hu : (value p T.B).eval 0 ≠ 0 := (T.at_zero p hx _).symm ▸ T.unit
  have hnB : value p T.B ≠ 0 := fun he => hu (by rw [he,eval_zero])
  let z := p 0 - C (T.x 0)
  have hnz := T.horizontal_ne p hd
  have hz' : 0 < rootMultiplicity 0 z :=
    (rootMultiplicity_pos hnz).mpr (by rw [IsRoot.def,eval_sub,hx,eval_C,sub_self])
  have h₁ : value p T.B * value p b = z * value p (T.divide b) :=
    T.formula p hf (not_ne_iff.mp hn)
  have h₂ : value p T.B * value p a = z * value p (T.divide a) := T.formula p hf hz
  have hv := mul_ne_zero hnB hi.1
  have hw : z * value p (T.divide b) ≠ 0 := h₁ ▸ hv
  have hi' : inverse p (T.divide a) (T.divide b) := by
    refine ⟨right_ne_zero_of_mul hw, mul_left_cancel₀ hnz ?_⟩
    rw [← mul_assoc,← h₁,mul_assoc,hi.2,h₂]
  have hmin : Nat.find hex ≤ d (T.divide b) :=
    Nat.find_min' hex ⟨_,_,hi',rfl⟩
  have hm := congrArg (rootMultiplicity 0) h₁
  rw [rootMultiplicity_mul hv,rootMultiplicity_mul hw,rootMultiplicity_eq_zero hu] at hm
  unfold d at *
  omega

end Chart

end BeyondBox.CurveValuation

end
