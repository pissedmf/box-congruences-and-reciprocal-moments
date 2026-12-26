module

public import BeyondBox.Osculation.Determinant

/-!
# Excessive contact at a moving smooth origin is exact

The first nonzero coefficient of the equation would contradict the
vanishing determinant. This bypasses generic separability of a map to
the plane.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Osculation

variable {R F : Type*} [CommRing R] [Field F] {e n : ℕ}

abbrev Plane (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

def grad (P : Plane F) (f : Fin 2 → F[X]) (j : Fin 2) : F :=
  (MvPolynomial.aeval f (MvPolynomial.pderiv j P)).eval 0

def SmoothAt (P : Plane F) (f : Fin 2 → F[X]) := ∃ j, grad P f j ≠ 0

theorem exact_contact [CharZero F] (q : R →+* F)
    (G : Plane R) (f : Fin 2 → F[X]) (d : Fin 2 → ℕ)
    (hd : ∀ i, (f i).natDegree ≤ d i)
    (hs : SmoothAt (G.map q) f)
    (he : X ^ (d 0+d 1+1) ∣ MvPolynomial.aeval f (G.map q))
    (D : Derivation ℤ F F) (hc : ∀ r, D (q r) = 0)
    {i : Fin 2} (ht : D ((f i).eval 0) ≠ 0) : MvPolynomial.aeval f (G.map q) = 0 := by
  let P := MvPolynomial.aeval f (G.map q)
  let A := fun j => MvPolynomial.aeval f ((MvPolynomial.pderiv j G).map q)
  have hu : ¬X^(0+1) ∣ A 0 ∨ ¬X^(0+1) ∣ A 1 := by
    obtain ⟨j,hj⟩ := hs
    unfold grad at hj
    rw [MvPolynomial.pderiv_map] at hj
    simp only [zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero]
    fin_cases j
    · exact Or.inl hj
    exact Or.inr hj
  have hv : vary D P = A 0 * vary D (f 0) + A 1 * vary D (f 1) := by
    have h := Smooth.chain q G f (vary D)
      (fun r => by rw [vary_constant,hc,map_zero]) (fun _ _ => map_add _ _ _)
      (fun x y => by rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]; ring)
    rw [Fin.sum_univ_two] at h
    exact h
  have hp : derivative P = A 0 * derivative (f 0) + A 1 * derivative (f 1) := by
    have h := Smooth.chain q G f derivative (fun _ => derivative_C)
      (fun _ _ => map_add _ _ _) (fun _ _ => derivative_mul)
    rw [Fin.sum_univ_two] at h
    exact h
  have h₀ := short D (f 0) (f 1) (hd 0) (hd 1)
    (eliminate _ _ _ _ _ _ hu (hp ▸ diff_dvd he) (hv ▸
      vary_dvd D ((pow_dvd_pow _ (Nat.le_succ _)).trans he)))
  refine transverse D P _ ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans he) ht ?_
  rw [hp,hv]
  fin_cases i
  · change _ * vary D (f 0) = _ * derivative (f 0)
    linear_combination -(A 1) * h₀
  change _ * vary D (f 1) = _ * derivative (f 1)
  linear_combination A 0 * h₀

end BeyondBox.Osculation
