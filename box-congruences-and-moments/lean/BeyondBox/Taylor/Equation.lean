module

public import BeyondBox.Taylor.Chain
public import BeyondBox.Smooth.Direction

/-!
# Transport a constant-coefficient relation through all jet levels
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Jet
open scoped Classical

namespace BeyondBox.Taylor

variable {F : Type*} [Field F] {n m J : ℕ} {p q x y : F[X]}

variable [CharZero F] {D B : Derivation ℤ F F} {u v : F}

def jetHom (D : Derivation ℤ F F) (J : ℕ) :
    F →+* (F[X] ⧸ Ideal.span ({(X:F[X])^(J+1)} : Set F[X])) where
  toFun u := cut J F (expansion D J u)
  map_zero' := by rw [fixed (map_zero D),map_zero,map_zero]
  map_one' := by rw [fixed (Derivation.map_one_eq_zero D),map_one,map_one]
  map_add' := fun u v => by rw [plus,map_add]
  map_mul' u v := by rw [← map_mul]; exact product D u v le_rfl

variable {σ : Type*} {H : MvPolynomial σ F} {z : σ → F}

theorem on_curve (hc : ∀ e, D (H.coeff e) = 0) (hz : MvPolynomial.eval z H = 0)
    (J : ℕ) : Same J (MvPolynomial.eval₂Hom C (expansion D J ∘ z) H) 0 := by
  have he : jetHom D J (MvPolynomial.eval z H) = 0 := by rw [hz,map_zero]
  rw [MvPolynomial.eval_eq,map_sum] at he
  simp only [map_mul,map_prod,map_pow] at he
  rw [Same,MvPolynomial.map_eval₂Hom,map_zero]
  refine Eq.trans ?_ he
  change MvPolynomial.eval₂ _ _ _ = _
  rw [MvPolynomial.eval₂_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [show jetHom D J (H.coeff e) = cut J F (C (H.coeff e)) by
    change cut _ _ (expansion _ _ _) = _
    rw [fixed (hc e)]]
  rfl

variable {E : Type*} [Field E] (φ : F →+* E) (s : E[X])

omit [CharZero F] in
theorem substitute {f : σ → F[X]} (he : Same J (MvPolynomial.eval₂Hom C f H) 0)
    (hs : s.eval 0 = 0) :
    Same J (MvPolynomial.aeval (fun i => ((f i).map φ).comp s) (H.map φ)) 0 := by
  let a : F[X] →+* E[X] := (compRingHom s).comp (mapRingHom φ)
  have hh : Same J (a (MvPolynomial.eval₂Hom C f H)) (a 0) := (he.map φ).comp hs
  rw [MvPolynomial.map_eval₂Hom,map_zero] at hh
  have hC : a.comp C = C.comp φ := by
    apply RingHom.ext
    intro x
    change ((C x).map φ).comp s = C _
    rw [map_C,C_comp]
  rw [hC] at hh
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_map,algebraMap_eq]
  exact hh

omit [CharZero F] in
theorem recover {f g : σ → E[X]} (he : Same J (MvPolynomial.aeval f (H.map φ)) 0)
    (h : ∀ i, Same J (f i) (g i)) (hd : ∀ i, (g i).natDegree ≤ m)
    (hb : H.totalDegree*m ≤ J) : MvPolynomial.aeval g (H.map φ) = 0 := by
  apply Same.exact_of_degree (n := J)
  · apply Same.trans _ he
    rw [Same,MvPolynomial.aeval_def,MvPolynomial.aeval_def,MvPolynomial.eval₂_comp_left,
      MvPolynomial.eval₂_comp_left]
    congr 1
    exact funext fun i => (h i).symm
  apply le_trans (Smooth.degree_subst hd _) hb
  exact Finset.sup_le fun _ hi => MvPolynomial.le_totalDegree
    (MvPolynomial.support_map_subset φ _ hi)

end BeyondBox.Taylor
