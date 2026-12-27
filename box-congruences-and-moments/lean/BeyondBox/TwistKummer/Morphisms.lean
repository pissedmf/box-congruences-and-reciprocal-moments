module

public import BeyondBox.TwistKummer.Identities
public import BeyondBox.TwistKummer.Geometric
public import Mathlib.Tactic.LinearCombination

/-!
# Actual odd maps on the regular affine locus of the binary cover
-/

@[expose] public section

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

namespace BeyondBox.TwistKummer


variable {A B : ℤ} {g : ℕ} {I : Type*} {Q : Presentation g I} {t : ℚ}

def RationalMap.value (r : RationalMap) (t : ℚ) := r.num.eval t / r.den.eval t

theorem RationalMap.at_value (r : RationalMap) (ht : r.den.eval t ≠ 0) :
    r.At t (r.value t) := ⟨ht, (div_mul_cancel₀ _ ht).symm⟩

theorem RationalMap.value_eq (r : RationalMap) {u : ℚ} (h : r.At t u) :
    r.value t = u := r.unique (r.at_value h.1) h

namespace Presentation

structure Domain (Q : Presentation g I) (t : ℚ) : Prop where
  den : Q.scale.den.eval t ≠ 0
  nonzero : Q.scale.value t ≠ 0
  x : ∀ i, (Q.x i).den.eval t ≠ 0
  z : ∀ i, (Q.z i).den.eval t ≠ 0

theorem Domain.of_at {v : ChartValue (cubic A B) I} (h : Q.At t v) : Q.Domain t := by
  refine ⟨h.2.1.1, ?_, fun i ↦ (h.2.2.1 i).1, fun i ↦ (h.2.2.2 i).1⟩
  rw [Q.scale.value_eq h.2.1]
  exact mul_ne_zero v.scale_ne (pow_ne_zero _ (by exact_mod_cast t.den_ne_zero))

theorem Identities.base (h : Q.Identities A B) (ht : Q.Domain t) :
    cubic A B ((Q.x none).value t) = Q.binary.branch.eval t * Q.scale.value t ^ 2 := by
  have he := congrArg (Polynomial.eval t) h.square
  simp only [eval_mul, eval_pow, (Q.x none).numerator_at ((Q.x none).at_value (ht.x none)),
    (Q.scale.at_value ht.den).2] at he
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 (ht.x none)) (pow_ne_zero 2 ht.den))
  linear_combination he

theorem Identities.relation (h : Q.Identities A B) (ht : Q.Domain t) (i : I) :
    (Q.z i).value t ^ 2 =
      cubic A B ((Q.x none).value t) * cubic A B ((Q.x (some i)).value t) := by
  have he := congrArg (Polynomial.eval t) (h.graph i)
  simp only [eval_mul, eval_pow, (Q.x none).numerator_at ((Q.x none).at_value (ht.x none)),
    (Q.x (some i)).numerator_at ((Q.x (some i)).at_value (ht.x (some i))),
    ((Q.z i).at_value (ht.z i)).2] at he
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (ht.z i))
    (mul_ne_zero (pow_ne_zero 3 (ht.x none)) (pow_ne_zero 3 (ht.x (some i)))))
  linear_combination he

open Geometric

def ordinate (Q : Presentation g I) (t : ℚ) (w : K) :=
  ordinates (fun i ↦ ((Q.z i).value t : K)) ((Q.scale.value t : K)*w)

theorem ordinate_odd (Q : Presentation g I) (t : ℚ) (w : K) (i : Option I) :
    Q.ordinate t (-w) i = -Q.ordinate t w i := by
  simp only [ordinate, mul_neg, ordinates_odd]

variable {w : K}

theorem Identities.smooth (h : Q.Identities A B) (e : 4*A^3 + 27*B^2 ≠ 0)
    (ht : Q.Domain t) (hw : w^2 = ((Q.binary.branch.eval t : ℚ) : K)) (hn : w ≠ 0)
    (i : Option I) :
    (curve A B).Nonsingular ((Q.x i).value t : K) (Q.ordinate t w i) := by
  have hs : (Q.scale.value t:K) ≠ 0 := by exact_mod_cast ht.nonzero
  let F : Option I → K := fun j ↦ (cubic A B ((Q.x j).value t) : K)
  have he : ((Q.scale.value t:K)*w)^2 = F none := by
    unfold F
    rw [mul_pow, hw, h.base ht, Rat.cast_mul, Rat.cast_pow, mul_comm]
  have hg (j : I) : ((Q.z j).value t : K)^2 = F none * F (some j) := by
    unfold F
    exact_mod_cast h.relation ht j
  have hy := ordinates_sq (mul_ne_zero hs hn) he hg i
  apply ((curve A B).equation_iff_nonsingular_of_Δ_ne_zero (discriminant e)).mp
  rw [equation_iff]
  simpa only [ordinate, F, cubic, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_intCast,
    curve, zero_mul, zero_add, add_zero] using hy

def toPoint (e : 4*A^3 + 27*B^2 ≠ 0) (h : Q.Identities A B)
    (ht : Q.Domain t) (hw : w^2 = ((Q.binary.branch.eval t : ℚ) : K)) (hn : w ≠ 0)
    (i : Option I) : (curve A B).Point :=
  Point.some _ _ (h.smooth e ht hw hn i)

end Presentation

end BeyondBox.TwistKummer
