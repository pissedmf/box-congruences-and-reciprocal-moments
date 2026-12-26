module

public import BeyondBox.Eliminant.Transfer

/-!
# Low polynomial jets solve every bounded relation exactly
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

variable [CharZero E] [IsAlgClosed E]
variable (f : Fin 2 → E[X]) {v : E[X]}

open Jet

variable [CharZero F] (φ : F →+* E) (G : Direction F)

def relations (D : ℕ) (H : MvPolynomial (Fin 2) F) :=
  H.totalDegree ≤ D ∧ (∀ e, G.delta (H.coeff e) = 0) ∧ MvPolynomial.eval G.XY H = 0

def solution (D : ℕ) : Prop :=
  ∃ p : Fin 2 → E[X], 0 < (p 0).natDegree ∧ (∀ i, (p i).eval 0 = φ (G.XY i)) ∧
    ∀ H, relations G D H → MvPolynomial.aeval p (H.map φ) = 0

omit [IsAlgClosed E] [CharZero E] in
theorem polynomial {D : ℕ} (h : lowPair (basePair φ G J) m J) (hJ : 0 < J)
    (hd : D*m ≤ J) : solution φ G D := by
  obtain ⟨u,p,hu,hn,he,hp⟩ := h
  have hz (i) : (p i).eval 0 = φ (G.XY i) := by
    rw [← coeff_zero_eq_eval_zero,← same_iff.mp (he i) 0 (Nat.zero_le _),
      coeff_zero_eq_eval_zero,eval_comp,hu,basePair,← coeff_zero_eq_eval_zero,coeff_map,
      coeff_zero_eq_eval_zero,pair,Function.comp_apply,Taylor.zero]
  refine ⟨p,?_,hz,?_⟩
  · have ha : Same J (p 0) (C (φ G.X) + u) := by
      refine (he 0).symm.trans ?_
      have hb := ((linear G hJ).map φ).comp hu
      rw [Polynomial.map_add,map_C,map_X,add_comp,C_comp,X_comp] at hb
      exact hb
    by_contra! hh
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
    rw [coeff_zero_eq_eval_zero,hz,show G.XY 0 = G.X by rfl] at hc
    apply hn
    rw [hc,same] at ha
    rw [same,sub_zero]
    simpa using ha
  intro H hH
  exact recover φ (substitute φ u (on_curve hH.2.1 hH.2.2 J) hu) he hp
    ((Nat.mul_le_mul_right m hH.1).trans hd)

end BeyondBox.Eliminant
