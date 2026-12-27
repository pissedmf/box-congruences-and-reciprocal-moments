module

public import BeyondBox.SupportModels.Base

/-!
# Determinants on a common graph of four subspaces
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open Matrix Module

namespace Saturation

variable {F : Type*} [Field F] [CharZero F]

/-- At one prime divisor, extend the intersection basis independently in the
two saturated lattices. The combined list has integral coordinates in the
saturated sum. Its index matrix does not have to be invertible locally. -/
structure Transition (F : Type*) [Field F] [CharZero F] where
  p : Poles.Place ℚ F
  O : Subring F
  integral : ∀ x : O, 0 ≤ p.v x.val
  k : ℕ
  u : ℕ
  v : ℕ
  I : Matrix (Fin k) (Fin k) F
  A : Matrix (Fin u) (Fin u) F
  B : Matrix (Fin v) (Fin v) F
  X : Matrix (Fin k) (Fin u) F
  Y : Matrix (Fin k) (Fin v) F
  Z : Matrix (Fin k) (Fin u ⊕ Fin v) F
  M : Matrix (Fin k ⊕ Fin u ⊕ Fin v) (Fin k ⊕ Fin u ⊕ Fin v) O
  fullI : I.det ≠ 0
  fullA : A.det ≠ 0
  fullB : B.det ≠ 0
  fullM : O.subtype M.det ≠ 0

namespace Transition

variable (T : Transition F)

def meet := T.p.ord T.I.det

def left := T.p.ord (fromBlocks T.I T.X 0 T.A).det

def right := T.p.ord (fromBlocks T.I T.Y 0 T.B).det

def join := T.p.ord ((T.O.subtype.mapMatrix T.M) *
  fromBlocks T.I T.Z 0 (fromBlocks T.A 0 0 T.B)).det

theorem index_nonnegative : 0 ≤ T.p.ord (T.O.subtype T.M.det) := by
  rw [← WithTop.coe_le_coe,T.p.coe T.fullM]
  exact T.integral T.M.det

theorem orders : T.left + T.right ≤ T.join + T.meet := by
  rw [left,right,join,meet,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,det_mul,
    ← RingHom.map_det,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,
    T.p.mul T.fullI T.fullA,T.p.mul T.fullI T.fullB,
    T.p.mul T.fullM (mul_ne_zero T.fullI (mul_ne_zero T.fullA T.fullB)),
    T.p.mul T.fullI (mul_ne_zero T.fullA T.fullB),T.p.mul T.fullA T.fullB]
  linarith only [T.index_nonnegative]

end Transition

variable {C : Type*} [AddCommGroup C] [Module ℝ C] {P : Polarization.Models C}
  {a b s i : C}

/-- Write all four line divisors on a common model using adapted rational
frames. All components occurring in any of these divisors are included. -/
structure Graph (F : Type*) [Field F] [CharZero F] (P : Polarization.Models C)
    (a b i s : C) where
  n : ℕ
  prime : Fin n → Transition F
  cls : Relative.Div n →+ C
  effective : ∀ D, 0 ≤ D → cls D ∈ P.effective
  left : cls (fun j => (prime j).left) = a
  right : cls (fun j => (prime j).right) = b
  meet : cls (fun j => (prime j).meet) = i
  join : cls (fun j => (prime j).join) = s

theorem Graph.effective_difference (G : Graph F P a b i s) :
    (s+i)-(a+b) ∈ P.effective := by
  have h := G.effective (((fun j => (G.prime j).join) + (fun j => (G.prime j).meet)) -
    ((fun j => (G.prime j).left) + (fun j => (G.prime j).right)))
    (sub_nonneg.mpr fun j => (G.prime j).orders)
  rw [map_sub,map_add,map_add,G.join,G.meet,G.left,G.right] at h
  exact h

structure BundleData (P : Polarization.Models C) (F : Type*) [Field F] [CharZero F] (n : ℕ) where
  det : Slope.Space F (Fin n) → C
  twist : ∀ U : Slope.Space F (Fin n), (finrank F U:ℝ) • P.H - det U ∈ P.nef
  graphs : ∀ U V, Nonempty (Graph F P (det U) (det V) (det (U ⊓ V)) (det (U ⊔ V)))

def BundleData.bundle {n : ℕ} (B : BundleData P F n) (G : Set (F ≃+* F)) :
    Polarization.Bundle P G (Fin n) where
  det := B.det
  twist := B.twist
  saturated U V := (Classical.choice (B.graphs U V)).effective_difference

end Saturation

end BeyondBox.SupportModels
