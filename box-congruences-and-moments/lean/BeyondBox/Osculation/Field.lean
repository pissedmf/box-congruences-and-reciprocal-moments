module

public import BeyondBox.Osculation.Exact

/-!
# Passing approximate contacts to a field of characteristic zero
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Osculation

variable {R F : Type*} [CommRing R] [Field F] {e n : ℕ}

variable {I : Type*} {A : I → Type*} [∀ i, Field (A i)]
  (q : (∀ i, A i) →+* F) (P : Plane (∀ i, A i)) (f : Fin 2 → Polynomial (∀ i, A i))

theorem smooth_limit (h : ∀ i, SmoothAt (P.map (proj A i)) (push (proj A i) f)) :
    SmoothAt (P.map q) (push q f) := by
  let v (j : Fin 2) := (MvPolynomial.aeval f (MvPolynomial.pderiv j P)).coeff 0
  have hv (i) : ∃ j, v j i ≠ 0 := by
    obtain ⟨j,hj⟩ := h i
    refine ⟨j,?_⟩
    change proj A i ((MvPolynomial.aeval f (MvPolynomial.pderiv j P)).coeff 0) ≠ 0
    rwa [← coeff_map,map_subst,← MvPolynomial.pderiv_map,coeff_zero_eq_eval_zero]
  obtain ⟨j,hj⟩ := one_survives q v hv
  refine ⟨j,?_⟩
  unfold v at hj
  rwa [← coeff_map,map_subst,← MvPolynomial.pderiv_map,coeff_zero_eq_eval_zero] at hj

theorem contact_limit (h : ∀ i, X^n ∣
    MvPolynomial.aeval (push (proj A i) f) (P.map (proj A i))) :
    X^n ∣ MvPolynomial.aeval (push q f) (P.map q) := by
  rw [← map_subst,X_pow_dvd_iff]
  intro j hj
  rw [coeff_map]
  suffices (MvPolynomial.aeval f P).coeff j = 0 by rw [this,map_zero]
  funext i
  change proj A i ((MvPolynomial.aeval f P).coeff j) = 0
  rw [← coeff_map,map_subst]
  exact X_pow_dvd_iff.mp (h i) j hj

theorem nonzero_limit (h : ∀ i,
    MvPolynomial.aeval (push (proj A i) f) (P.map (proj A i)) ≠ 0) :
    MvPolynomial.aeval (push q f) (P.map q) ≠ 0 := by
  intro hz
  rw [← map_subst] at hz
  obtain ⟨i,hi⟩ := common q (fun _ : Unit => MvPolynomial.aeval f P) (fun _ => hz)
  apply h i
  rw [← map_subst]
  exact hi ()

end BeyondBox.Osculation
