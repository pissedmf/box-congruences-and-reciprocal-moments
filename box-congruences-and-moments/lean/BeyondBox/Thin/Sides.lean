module

public import BeyondBox.Thin.Rectangle

/-!
# A family containing both the initial rectangle and its long dilate
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

structure Sides (C X J A B : ℝ) : Prop where
  area : A*B ≤ C^2*X^2
  low : X / exp J ≤ A
  low' : X / exp J ≤ B
  high : A ≤ C*X*exp (J/2)
  high' : B ≤ C*X*exp (J/2)

theorem Sides.switch (h : Sides C X J A B) : Sides C X J B A :=
  ⟨by rw [mul_comm]; exact h.area,h.low',h.low,h.high',h.high⟩

def shortError (K J : ℝ) := (8+K*J^2)*exp (-10*J)
def margin (K J ε : ℝ) := K*J^2*exp (-ε^2*J)

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
include g h

theorem Setup.ap : 0 < A :=
  lt_of_lt_of_le (by have := g.xp; positivity) h.low

theorem Setup.ordinary (hs : S ⊆ segmentN ⌊A⌋₊) (hf : 0 ≤ F) (hF : (S.card:ℝ) ≤ A*F) :
    ((region M S (segmentN ⌊B⌋₊)).card:ℝ) ≤ (X/H) *
      ((9*C^3+8*C)*exp ((1-7*ε)*J)*F + margin K J ε) := by
  have hx := g.xp
  have hh := g.hp
  have hc := g.cp'
  have hj := g.jp
  have he := g.ep
  have hl : exp (J/2) ≤ exp J := exp_le_exp.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ C*X by positivity)
  have hb : Box (3*C) X J ε (ε*J) A B := by
    refine ⟨(g.ap h).le,(g.ap h.switch).le,h.area.trans (by gcongr; linarith),Or.inr ?_⟩
    linarith [h.high,h.high',show 0 < C*X*exp J by positivity]
  refine (g.bound_rows hb (by positivity) hs hf hF).trans ?_
  have h₀ : 1 ≤ exp ((1-7*ε)*J) := one_le_exp (mul_nonneg (by linarith [g.small]) hj.le)
  have h₁ : 8*exp (ε*J)*(A*F) ≤ (X/H)*(8*C*exp ((1-7*ε)*J)*F) := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.high hf)
      (by positivity : 0 ≤ 8*exp (ε*J))) ?_
    have hw := mul_le_mul_of_nonneg_left g.magnitude
      (show 0 ≤ 8*C*X*F*(exp (ε*J)*exp (J/2)) by positivity)
    rw [width,← exp_add,mul_assoc (8*C*X*F) _ (exp _),← exp_add,show ε*J+J/2+(1/2-8*ε)*J =
      (1-7*ε)*J by ring] at hw
    rw [div_mul_eq_mul_div,le_div_iff₀ hh]
    rw [exp_add] at hw
    linarith only [hw]
  have h₂ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ X/H*(9*C^3*F) by positivity)
  rw [show -ε*(ε*J) = -ε^2*J by ring]
  unfold margin
  linarith only [h₁,h₂]

theorem Setup.moved (hl : C ≤ exp J) (hp : exp (start ε J) ≤ P)
    (hs : S ⊆ segmentN ⌊A/P⌋₊) (hf : 0 ≤ F) (hF : (S.card:ℝ) ≤ A/P*F) :
    ((region M S (segmentN ⌊3*P*B⌋₊)).card:ℝ) ≤ (X/H) *
      (9*C^3*F + shortError K J) := by
  have hx := g.xp
  have hh := g.hp
  have hc := g.cp'
  have hj := g.jp
  have he := g.ep
  have ht := g.ap h
  have hP := (exp_pos _).trans_le hp
  have hy := g.ap h.switch
  let k := 10/ε * J
  have hk : (1+2*ε)*J ≤ k :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ he).mpr (by nlinarith [g.small])) hj.le
  have hb : Box (3*C) X J ε k (A/P) (3*P*B) := by
    refine ⟨by positivity,by positivity,?_,Or.inl hk⟩
    field_simp
    linarith [h.area,show 0 < C^2*X^2 by positivity]
  have hf' := min_le_left F 1
  have hF' : (S.card:ℝ) ≤ A/P*min F 1 := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ A/P),mul_one,le_min_iff]
    exact ⟨hF,(Nat.cast_le.mpr ((card_le_card hs).trans_eq (segment_card _))).trans
      (Nat.floor_le (by positivity))⟩
  refine (g.bound_rows hb (by unfold k; positivity) hs (le_min hf zero_le_one) hF').trans ?_
  have h₀ : 8*exp k*(A/P*min F 1) ≤ 8*exp (-10*J)*(X/H) := by
    have hu : k+J/2+J+J ≤ -10*J+start ε J := by
      unfold k start
      field_simp
      nlinarith [g.small]
    have hw := exp_le_exp.mpr hu
    simp only [exp_add] at hw
    have hi : exp k*A*H ≤ exp (-10*J)*X*P := by
      refine le_trans (b:=exp k*(exp J*X*exp (J/2))*exp J)
        (by have := h.high; have := g.up; gcongr; exact h.high.trans (by gcongr)) ?_
      nlinarith only [mul_le_mul_of_nonneg_right hw hx.le,
        mul_le_mul_of_nonneg_left hp (show 0 ≤ exp (-10*J)*X by positivity)]
    refine le_trans (b:=8*exp k*(A/P*1)) (by gcongr; exact min_le_right _ _) ?_
    field_simp at hi ⊢
    linarith only [hi]
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf' (show 0 ≤ 9*C^3 by positivity)) (show 0 ≤ X/H by positivity)
  rw [show -ε*k = -10*J by unfold k; field_simp]
  unfold shortError
  linarith only [h₀,h₁]

end Thin

end BeyondBox.Pairs
