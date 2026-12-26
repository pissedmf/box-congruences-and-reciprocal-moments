module

public import BeyondBox.Slicing.Budget

/-!
# The ordinary planes of a birational projection

A geometric input assigns each plane either a path-free model or a
polynomial normalization, with a bounded singular allowance. In the
nonlinear boundary case only the path-free option is allowed.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Curves
open scoped Classical

namespace BeyondBox.Slicing

open scoped Pointwise

variable {p k m n r : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} {B C H : ℝ}
  {E : Finset (Fin 2 → ZMod p)} {linear : Bool}

def Ordinary (p : ℕ) [Fact p.Prime] (k d r : ℕ) (linear : Bool)
    (E : Finset (Fin 2 → ZMod p)) : Prop :=
  ∃ F : Equations (Fin 2) p, (∀ Q ∈ F, Q.totalDegree ≤ d) ∧
    ((∀ x ∈ E, Root F x ∧ Rigid F k x) ∨
      (linear = true ∧ ∃ X ⊆ E, (E \ X).card ≤ r ∧
        ∃ (u : X → Closure p) (P : Fin 2 → Poly p),
          Parametrized F k Subtype.val u P ∧ ∃ i, (P i).natDegree = d))

def exponent (d : ℕ) (linear : Bool) : ℝ := if linear then (d : ℝ)⁻¹ else 0

def planeCost (k m r : ℕ) (C : ℝ) := 1 + Curves.cost m k 2 C + r

theorem ordinary (hs : S.Nonempty) (hh : 1 ≤ H)
    (ht : (S.card : ℝ)^(m+1) ≤ H * p)
    (hB : 1 ≤ B) (hbudget : Budget p k (m+1) S B)
    (hC : 0 ≤ C) (hd : ((S+S).card : ℝ) ≤ C * S.card)
    (hx : E ⊆ box (sides S)) (hg : Ordinary p k (m+1) r linear E) :
    (E.card : ℝ) ≤ planeCost k m r C * (B * H^2) * (S.card : ℝ)^exponent (m+1) linear := by
  obtain ⟨l,hl,hu,hf,h₁,h₂⟩ := rescale hs hh ht
  obtain ⟨F,hF,hr⟩ := hg
  have hs' (i) : (sides S i).Nonempty := hs
  have hv (i) : l ≤ (sides S i).card := hu
  have hw (Q) (hQ : Q ∈ F) : BoxMoments.Grid.Supported (window (m+1)) Q :=
    BoxMoments.Grid.simplex_supported (hF Q hQ)
  let U := B * penalty (sides S) (fun _ => l)
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hB h₁
  have hU' : U ≤ B * H^2 := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hc : 0 ≤ Curves.cost m k 2 C := by unfold Curves.cost root; positivity
  have hc' : 1 ≤ planeCost k m r C := by unfold planeCost; linarith
  have hS : 1 ≤ (S.card : ℝ)^exponent (m+1) linear := Real.one_le_rpow
    (Nat.one_le_cast.mpr hs.card_pos) (by unfold exponent; split <;> positivity)
  rcases hr with hr|⟨rfl,X,hX,hR,u,P,hp,i,hi⟩
  · have h := scaled hbudget.single hs' (fun i => hl) hv hf hw E hx
      (fun x h => (hr _ h).1) (fun x h => (hr _ h).2)
    exact h.trans (hU'.trans ((le_mul_of_one_le_left (by positivity) hc').trans
      (le_mul_of_one_le_right (by positivity) hS)))
  · have h := scaled_points hp Subtype.val_injective (fun x => hx (hX x.property))
      (BoxMoments.Grid.simplex_window (Nat.succ_pos m)) hw hs' (fun i => hl) hv hf
      hbudget.copies hi hU hC hd
    rw [Fintype.card_coe,Fintype.card_fin] at h
    have hE : E.card ≤ X.card + r := by
      have := card_sdiff_add_card_eq_card hX
      omega
    have hh' : (E.card : ℝ) ≤ X.card + (r : ℝ) := by exact_mod_cast hE
    let V := (S.card : ℝ)^exponent (m+1) true
    have hV : 1 ≤ V := hS
    have hh'' : (X.card : ℝ) ≤ Curves.cost m k 2 C * U * V := h
    have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU' hc)
      (zero_le_one.trans hV)
    have hy := one_le_mul_of_one_le_of_one_le (hU.trans hU') hV
    have hr' := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) r) hy
    change _ ≤ planeCost k m r C * (B * H^2) * V
    unfold planeCost
    linarith only [hh',hh'',hz,hy,hr']

end BeyondBox.Slicing
