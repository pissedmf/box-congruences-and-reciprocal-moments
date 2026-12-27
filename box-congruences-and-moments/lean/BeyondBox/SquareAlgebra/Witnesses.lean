module

public import BeyondBox.SquareAlgebra.Gram
public import BeyondBox.SquareAlgebra.TracePrime

/-!
# Two trace witnesses for maximality
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

open Module

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] {y : A}

private def linear (a b c d e : ℤ) (y : A) :=
  a • y^0 + b • y^1 + c • y^2 + d • y^3 + e • y^4

private theorem trace_linear (h : Moments y) (a b c d e : ℤ) :
    Algebra.trace ℤ A (linear a b c d e y) =
      a*5 - b*19 + c*2937 - d*40696 + e*2715041 := by
  simp only [linear, map_add, map_smul, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), powerTr, smul_eq_mul]
  ring

theorem prime_witness (B : Basis ι ℤ A) (hp : Nat.Prime 31)
    (h : g y = 0) (hm : Moments y) : (31 : ℤ) ∣ Algebra.discr ℤ B := by
  let x := y^3 + 11*y^2 + 6*y + 8
  have e : x^2 = ((31 : ℕ) : A) * linear 162769 15782 (-11542) 555 44 y := by
    unfold g at h
    simp [x, linear, zsmul_eq_mul]
    linear_combination (y+3)*h
  have hs : ((31 : ℕ) : A) ∣ x^2 := ⟨_, e⟩
  have ht : ¬ ((31 : ℕ) : ℤ)^2 ∣ Algebra.trace ℤ A (x^2) := by
    rw [e, ← nsmul_eq_mul, map_nsmul, trace_linear hm]
    decide
  exact ramified_criterion B hp hs ht

theorem large_witness (B : Basis ι ℤ A)
    (h : g y = 0) (hm : Moments y) : (2585830103 : ℤ) ∣ Algebra.discr ℤ B := by
  let x := y^3 + 155788839*y^2 + 73493298*y - 727027752
  have e : x^2 = ((2585830103 : ℕ) : A) *
      linear 204612593 (-41374418) (-85512286) 8855675 9385828 y := by
    unfold g at h
    simp [x, linear, zsmul_eq_mul]
    linear_combination (y + 311577659)*h
  have hs : ((2585830103 : ℕ) : A) ∣ x^2 := ⟨_, e⟩
  have ht : ¬ ((2585830103 : ℕ) : ℤ)^2 ∣ Algebra.trace ℤ A (x^2) := by
    rw [e, ← nsmul_eq_mul, map_nsmul, trace_linear hm]
    decide
  exact ramified_criterion B large_prime hs ht

end BeyondBox.SquareAlgebra.Example
