module

public import BeyondBox.Size.Fix

/-!
# Differentiating a contact after clearing the Laurent denominators
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {K : Type} [Field K] {r : ℕ}
  {D : Scale K} {A : Subfield K} {x z : K} {S : Set K} {T : D.Res}

open Jacobian

variable {R : Type} [CommRing R] {B : Derivation ℤ K K} {b n : ℕ}

abbrev Plane (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

open MvPolynomial in
theorem chain (φ : R →+* K[X]) (G : Plane R) (f : Fin 2 → K[X])
    (hc : ∀ e, vary B (φ e) = 0) :
    vary B (MvPolynomial.eval₂Hom φ f G) =
      ∑ j, MvPolynomial.eval₂Hom φ f (pderiv j G) * vary B (f j) := by
  have hm (x y : K[X]) : vary B (x*y) = vary B x * y + x * vary B y := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  induction G using MvPolynomial.induction_on with
  | C r => simp [hc]
  | add P Q hP hQ => simp only [map_add,hP,hQ,add_mul,sum_add_distrib]
  | mul_X P i hP =>
    simp only [map_mul,MvPolynomial.eval₂Hom_X',hm,hP,pderiv_mul,map_add,add_mul,
      sum_add_distrib,Finset.sum_mul]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · rw [sum_eq_single i]
      · simp
      · intro j _ hji
        simp [pderiv_X_of_ne (Ne.symm hji)]
      · simp

theorem cleared (φ : R →+* K[X]) (G : Plane R) (f w : Fin 2 → K[X])
    (hc : ∀ e, vary B (φ e) = 0) (hw : ∀ i, vary B (f i) = X^b * w i)
    (hd : X^(b+n) ∣ MvPolynomial.eval₂Hom φ f G) :
    X^n ∣ MvPolynomial.eval₂Hom φ f (MvPolynomial.pderiv 0 G) * w 0 +
      MvPolynomial.eval₂Hom φ f (MvPolynomial.pderiv 1 G) * w 1 := by
  have h := Osculation.vary_dvd B hd
  rw [chain φ G f hc,Fin.sum_univ_two,hw,hw,pow_add,mul_left_comm _ (X^b),
    mul_left_comm _ (X^b),← mul_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero b (X_ne_zero (R := K)))).mp h

theorem vary_X (B : Derivation ℤ K K) : vary B X = 0 := by
  ext n
  rw [coeff_vary,coeff_X,coeff_zero]
  split <;> simp

theorem evaluate (B : Derivation ℤ K K) (hz : B z = 0) (p : K[X]) :
    B (p.eval z) = (vary B p).eval z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add,map_add,hp,hq,map_add,eval_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X,Derivation.leibniz,
      Derivation.leibniz_pow,hz,Derivation.leibniz,Derivation.leibniz_pow,vary_X]
    simp [vary_constant,smul_eq_mul]
    exact mul_comm _ _

end BeyondBox.Size
