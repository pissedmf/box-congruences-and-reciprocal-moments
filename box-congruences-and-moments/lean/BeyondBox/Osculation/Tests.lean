module

public import BeyondBox.Osculation.Equations

/-!
# Finite integral tests for a polynomial pair with excessive contact
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Osculation

variable {R F : Type} [CommRing R] [Field F] {e n : ℕ}

open BoxMoments

variable {ι : Type} {K : ℕ}

variable (P : Plane R) (z : Fin 2 → R) (d : Fin 2 → ℕ)

theorem shape_scale (P : Plane F) (f : Fin 2 → F[X]) (h : Shape P d f) (t : F) :
    Shape P d (fun i => compRingHom (C t * X) (f i)) := by
  have hc : (algebraMap F F[X]).comp (RingHom.id F) =
      (compRingHom (C t * X)).comp (algebraMap F F[X]) :=
    RingHom.ext fun _ => C_comp.symm
  have he := MvPolynomial.map_aeval_eq_aeval_map _ _ hc P f
  rw [MvPolynomial.map_id] at he
  constructor
  · intro i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    change ((f i).comp _).coeff n = 0
    rw [comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt ((h.1 i).trans_lt hn),zero_mul]
  rw [← he,X_pow_dvd_iff]
  intro n hn
  change ((MvPolynomial.aeval f P).comp _).coeff n = 0
  rw [comp_C_mul_X_coeff,X_pow_dvd_iff.mp h.2 n hn,zero_mul]

theorem stable (K : ℕ) : Cone.Stable (system P z d K) := by
  intro L _ q a h t
  rw [root,change]
  exact shape_scale d _ _ ((root _ _ _ _ _).mp h) _

def Exceptional (P : Plane F) (z : Fin 2 → F) (d : Fin 2 → ℕ) : Prop :=
  ∃ f : Fin 2 → F[X], (∀ i, (f i).eval 0 = z i) ∧ Shape P d f ∧
    ∃ i, (f i).natDegree ≠ 0

theorem exceptional_iff (q : R →+* F) :
    Exceptional (P.map q) (q ∘ z) d ↔ Cone.Admits (system P z d (d 0+d 1)) q := by
  constructor
  · rintro ⟨f,h₀,h,hf⟩
    have hd (i) : (f i).natDegree ≤ d 0+d 1 := (h.1 i).trans (by fin_cases i <;> simp)
    obtain ⟨a,rfl⟩ := represent _ hd h₀
    exact ⟨a,(root _ _ _ _ _).mpr h,(nonconstant _ _).mpr hf⟩
  rintro ⟨a,h,ha⟩
  exact ⟨_,origin _ a,(root _ _ _ _ _).mp h,(nonconstant _ _).mp ha⟩

variable [IsNoetherianRing R]

def tests := Cone.tests (system P z d (d 0+d 1))

/-- In particular the base may be the polynomial ring over ℤ in all
coefficients of the bounded plane equation and both coordinates. -/
theorem criterion [IsAlgClosed F] (q : R →+* F) :
    ¬ Exceptional (P.map q) (q ∘ z) d ↔ ∃ u ∈ tests P z d, q u ≠ 0 := by
  rw [exceptional_iff]
  exact Cone.finite_test _ (stable P z d _)

end BeyondBox.Osculation
