module

public import BeyondBox.Osculation.Jets

/-!
# A weighted cone cutting out bounded contact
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

abbrev Variables (K : ℕ) := Cone.Index (Fin 2) K

def Shape (P : Plane F) (d : Fin 2 → ℕ) (f : Fin 2 → F[X]) :=
  (∀ i, (f i).natDegree ≤ d i) ∧ X^(d 0+d 1+1) ∣ MvPolynomial.aeval f P

abbrev Ring (R : Type) [CommRing R] (K : ℕ) := MvPolynomial (Variables K) R

def universal (z : Fin 2 → R) (K : ℕ) : Fin 2 → Polynomial (Ring R K) :=
  jet (MvPolynomial.C ∘ z) MvPolynomial.X

def system (K : ℕ) : Cone.Equations R (Fin 2) K :=
  {u | (∃ i n, d i < n ∧ u = (universal z K i).coeff n) ∨
       ∃ n < d 0+d 1+1, u = (MvPolynomial.aeval (universal z K) (P.map (MvPolynomial.C (σ := Variables K)))).coeff n}

variable (q : R →+* F) (a : Variables K → F)

theorem evaluate :
    push (MvPolynomial.eval₂Hom q a) (universal z K) = jet (q ∘ z) a := by
  unfold universal
  rw [push_jet]
  congr 1
  · funext j
    simp
  funext j
  simp

theorem root :
    Cone.Root (system P z d K) q a ↔ Shape (P.map q) d (jet (q ∘ z) a) := by
  have hu (n i) :
      (MvPolynomial.eval₂Hom q a) ((universal z K i).coeff n) =
        (jet (q ∘ z) a i).coeff n := by
    rw [← evaluate z q a,push,coeff_map]
  have he (n) : (MvPolynomial.eval₂Hom q a)
      ((MvPolynomial.aeval (universal z K) (P.map (MvPolynomial.C (σ := Variables K)))).coeff n) =
      (MvPolynomial.aeval (jet (q ∘ z) a) (P.map q)).coeff n := by
    rw [← coeff_map,map_subst,evaluate,MvPolynomial.map_map]
    rw [show (MvPolynomial.eval₂Hom q a).comp MvPolynomial.C = q from
      RingHom.ext (fun _ => MvPolynomial.eval₂Hom_C ..)]
  rw [Shape,X_pow_dvd_iff]
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h
    exact ⟨fun i n hn => (hu _ _).symm.trans (h _ (Or.inl ⟨i,n,hn,rfl⟩)),
      fun n hn => (he _).symm.trans (h _ (Or.inr ⟨n,hn,rfl⟩))⟩
  rintro ⟨hd,hv⟩ u (⟨i,n,hn,rfl⟩|⟨n,hn,rfl⟩)
  · exact (hu _ _).trans (hd i n hn)
  exact (he _).trans (hv n hn)

end BeyondBox.Osculation
