module

public import BeyondBox.Smooth.Direction
public import BeyondBox.Jacobian.Derivations

/-!
# The chain rule along a path with coefficients in a fixed ring

This formulation works for coefficient derivations as well as for
the derivative in the polynomial variable.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {ι R F : Type*} [Fintype ι] [CommRing R] [Field F]

open MvPolynomial in
theorem chain (φ : R →+* F) (G : MvPolynomial ι R) (f : ι → F[X])
    (D : F[X] → F[X]) (hc : ∀ r : R, D (Polynomial.C (φ r)) = 0)
    (ha : ∀ P Q, D (P + Q) = D P + D Q)
    (hm : ∀ P Q, D (P * Q) = D P * Q + P * D Q) :
    D (MvPolynomial.aeval f (G.map φ)) =
      ∑ j, MvPolynomial.aeval f ((pderiv j G).map φ) * D (f j) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [hc]
  | add P Q hP hQ => simp only [map_add,ha,hP,hQ,add_mul,sum_add_distrib]
  | mul_X P i hP =>
    simp only [map_mul,MvPolynomial.map_X,MvPolynomial.aeval_X,hm,hP,pderiv_mul,map_add,add_mul,
      sum_add_distrib,Finset.sum_mul]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · rw [sum_eq_single i]
      · simp
      · intro j _ hji
        simp [pderiv_X_of_ne (Ne.symm hji)]
      · simp

theorem derivative_subst (G : MvPolynomial ι F) (f : ι → F[X]) :
    derivative (MvPolynomial.aeval f G) =
      ∑ j, MvPolynomial.aeval f (MvPolynomial.pderiv j G) * derivative (f j) := by
  simpa [MvPolynomial.map_id] using chain (RingHom.id F) G f derivative (fun _ => derivative_C)
    (fun _ _ => map_add _ _ _) fun P Q => by rw [derivative_mul]

omit [Fintype ι] in
theorem evaluate (G : MvPolynomial ι F) (f : ι → F[X]) (t : F) :
    (MvPolynomial.aeval f G).eval t = MvPolynomial.eval (fun i => (f i).eval t) G := by
  have h : (evalRingHom t).comp (MvPolynomial.aeval f).toRingHom =
      (MvPolynomial.eval (fun i => (f i).eval t) : MvPolynomial ι F →+* F) := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp
  exact DFunLike.congr_fun h G

end BeyondBox.Smooth
