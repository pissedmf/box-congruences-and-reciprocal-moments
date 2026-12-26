module

public import BeyondBox.Size.Clearing

/-!
# A finite contact equation before differentiation
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {K : Type} [Field K] {r : ℕ}
  {D : Scale K} {A : Subfield K} {x z : K} {S : Set K} {T : D.Res}

open Jacobian

structure Equation (D : Scale K) (A : Subfield K) (z : K) (S : Set K) where
  R : Subring K[X]
  stable : ∀ B, Allowed D A z S B → ∀ p : R, vary B (p:K[X]) = 0
  G : Plane R
  base : Fin 2 → R
  move : Fin 2 → K[X]
  b : ℕ
  n : ℕ
  e : ℕ
  slope : ℝ
  weight : Fin 2 → ℝ
  nonneg : 0 ≤ slope
  bound : ∀ i, Ramp D slope (weight i) (move i)

namespace Equation

variable (Q : Equation D A z S)

def f (j) := (Q.base j:K[X]) + X^Q.b * Q.move j

def point (j) := (Q.base j:K[X]).eval z / z^Q.b + (Q.move j).eval z

def grad (j) := MvPolynomial.eval₂Hom Q.R.subtype Q.f (MvPolynomial.pderiv j Q.G)

def contact (δ : ℝ) :=
  X^(Q.b+(Q.n+Q.e)) ∣ MvPolynomial.eval₂Hom Q.R.subtype Q.f Q.G ∧
  (¬ X^(Q.e+1) ∣ Q.grad 0 ∨ ¬ X^(Q.e+1) ∣ Q.grad 1) ∧
  δ ≤ Q.n*Q.slope - (Q.weight 0 + Q.weight 1)

variable {B : Derivation ℤ K K} {δ : ℝ}

theorem column (h : Allowed D A z S B) (i) :
    vary B (Q.f i) = X^Q.b * vary B (Q.move i) := by
  rw [f,map_add,Q.stable _ h,zero_add,Derivation.leibniz,Derivation.leibniz_pow,vary_X]
  simp [smul_eq_mul]

theorem equation (h : Allowed D A z S B) (i) :
    B (Q.point i) = (vary B (Q.move i)).eval z := by
  rw [point,map_add,evaluate _ h.fixed (Q.move _),div_eq_mul_inv,Derivation.leibniz,
    evaluate _ h.fixed,Q.stable _ h,Derivation.leibniz_inv,Derivation.leibniz_pow,h.fixed]
  simp

theorem ramp (h : Allowed D A z S B) (i) :
    Ramp D Q.slope (Q.weight i) (vary B (Q.move i)) :=
  fun j => h.good _ _ (Q.bound i j)

theorem tangent (h : Allowed D A z S B) (he : Q.contact δ) :
    X^(Q.n+Q.e) ∣ Q.grad 0 * vary B (Q.move 0) + Q.grad 1 * vary B (Q.move 1) :=
  cleared Q.R.subtype Q.G Q.f (fun i => vary B (Q.move i))
    (Q.stable _ h) (Q.column h) he.1

theorem site {C : Derivation ℤ K K} (he : Q.contact δ)
    (h : Allowed D A z S B) (g : Allowed D A z S C) :
    Site D z (B (Q.point 0)) (B (Q.point 1)) (C (Q.point 0)) (C (Q.point 1)) δ :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,(Q.equation h 0).symm,(Q.equation h 1).symm,
    (Q.equation g 0).symm,(Q.equation g 1).symm,he.2.1,Q.tangent h he,Q.tangent g he,
    Q.ramp h 0,Q.ramp h 1,Q.ramp g 0,Q.ramp g 1,Q.nonneg,he.2.2⟩

end Equation

end BeyondBox.Size
