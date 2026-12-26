module

public import BeyondBox.Size.Forms
public import BeyondBox.Eliminant.Solution

/-!
# From linearly many independent tangents to a parametrized relation
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

open Jet

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _

open Eliminant

namespace Window

theorem entries (hg : U.Growing) (G : Direction U.Limit) (J : ℕ)
    (B : Derivation ℤ U.Limit U.Limit) (h₁ : V.HasCost B G.X 1)
    (h₂ : V.HasCost B G.Y 1) (i : Params J) : V.Short 1 (data G J B i) := by
  have hz : V.HasCost B (G.XY i.1) 1 := by
    unfold Direction.XY
    split <;> assumption
  rw [data,readPair,pair,Function.comp_apply,
    Taylor.coeff _ _ (Nat.le_of_lt_succ i.2.isLt),div_eq_mul_inv]
  have h := (hz i.2.val).mul (V.inverse hg _ (Nat.factorial_pos i.2.val))
  rw [add_zero] at h
  exact h

end Window

namespace Table

variable (T : Table V) (G : Direction U.Limit) {E : Type}
  [Field E] [CharZero E] [IsAlgClosed E] (φ : U.Limit →+* E)

theorem parametrizes {C : ℕ} (hg : U.Growing) (h : T.Realizes G) (hc : T.Many C)
    (hr : Family.Projection E) (D : ℕ) : solution φ G D := by
  let _ := U.char_zero hg
  obtain ⟨J,m,N,hJ,hp,hN,hd,hw⟩ := choose_order C D
  rcases descend (m := m) φ G hr hJ hp hN with hs|⟨P,hP,hx,hi⟩
  · exact polynomial φ G hs hJ hd
  exact (hx (T.invariant G hg h (T.wins hc hw) P hP (data G J)
    (fun B _ => Window.entries hg G J B) _ hi)).elim

theorem parametrized_curve {C : ℕ} (hg : U.Growing) (h : T.Realizes G) (hc : T.Many C)
    (hr : Family.Projection E) :
    ∃ (P : MvPolynomial (Fin 2) U.Limit) (p : Fin 2 → E[X]),
      P ≠ 0 ∧ relations G (2*(4*C+3)) P ∧ 0 < (p 0).natDegree ∧
      (∀ i, (p i).eval 0 = φ (G.XY i)) ∧ MvPolynomial.aeval p (P.map φ) = 0 := by
  obtain ⟨P,hP,hd,he,hx⟩ := T.bounded G hg h hc
  obtain ⟨p,hp,hz,hs⟩ := T.parametrizes G φ hg h hc hr (2*(4*C+3))
  exact ⟨P,p,hP,⟨hd,he,hx⟩,hp,hz,hs P ⟨hd,he,hx⟩⟩

end Table

end BeyondBox.Size
