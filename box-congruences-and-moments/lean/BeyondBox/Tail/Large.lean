module

public import BeyondBox.Tail.Complete

/-!
# Large groups by the residue gap and the pointwise divisor estimate
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

variable (g : Range C X δ r)
include g

def largeCost (C δ : ℝ) := (4*C^3+7*C^2+4*C)*cost (δ/24)

theorem Range.crude (hd : 1 ≤ D) (ht : exp (δ/4*log X) ≤ D)
    (hi : D ≤ C^2 * exp ((1-δ)*log X)) :
    D * ((products r C X D).card:ℝ) ≤
    (4*C^3+7*C^2+4*C) * exp ((1-δ/4)*log X) := by
  have hx := g.xp
  have hc := g.cp
  have hp := zero_lt_one.trans_le hd
  refine (mul_le_mul_of_nonneg_left (g.raw hd hi) hp.le).trans ?_
  rw [volume,show D*(4*C^3*X/D^2+(7*C^2+4*C)*exp ((1-δ)*log X)/D) =
    4*C^3*(X/D)+(7*C^2+4*C)*exp ((1-δ)*log X) by field_simp,
    add_assoc (4*C^3),add_mul (4*C^3)]
  have he : X/D ≤ exp ((1-δ/4)*log X) := by
    rw [sub_mul,one_mul,exp_sub,exp_log hx]
    exact div_le_div_of_nonneg_left hx.le (exp_pos _) ht
  have hf : exp ((1-δ)*log X) ≤ exp ((1-δ/4)*log X) := by
    rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith [g.pos]) (log_nonneg g.base)
  gcongr

theorem Range.large (hd : 1 ≤ D) (ht : exp (δ/4*log X) ≤ D)
    (h : A*B ≤ top C X D) (hs : ∀ v ∈ s, In (r:ℝ) A B (gap C X D) v) :
    D*s.card ≤ largeCost C δ * X * exp (-(δ/16)*log D) := by
  have hc := g.cp
  have hx := g.xp
  have hp := zero_lt_one.trans_le hd
  have hδ := g.pos
  have hk : 0 < cost (δ/24) := exp_pos _
  rcases s.eq_empty_or_nonempty with h₀|⟨v,hv⟩
  · rw [h₀,card_empty,Nat.cast_zero,mul_zero]
    unfold largeCost; positivity
  have hi := g.force h hd (hs v hv)
  have hi' : log D ≤ 2*log X := by
    have hb : C^2*exp ((1-δ)*log X) ≤ X*exp (log X) :=
      mul_le_mul g.cx (exp_le_exp.mpr (by nlinarith [log_nonneg g.base])) (exp_pos _).le hx.le
    rw [two_mul,← log_mul hx.ne' hx.ne']
    rw [exp_log hx] at hb
    exact log_le_log hp (hi.trans hb)
  have hl := g.arc hd
  have hw := collect h hl.1 hl.2 hs
  have ha (w) (hw : w ∈ products r C X D) :
      (w.divisors.card:ℝ) ≤ cost (δ/24) * exp (δ/8*log X) := by
    obtain ⟨hw,hu⟩ := g.small_product hd hw
    refine (pointwise hw (show 0 < δ/24 by positivity) (by linarith [g.small])).trans ?_
    have he := log_le_log (show (0:ℝ) < w by exact_mod_cast hw) hu
    rw [log_pow,Nat.cast_ofNat] at he
    apply mul_le_mul_of_nonneg_left _ hk.le
    rw [exp_le_exp]
    nlinarith
  have hh := hw.trans (sum_le_card_nsmul _ _ _ ha)
  rw [nsmul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh hp.le).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (g.crude hd ht hi) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← exp_add,← show largeCost C δ =
    (4*C^3+7*C^2+4*C)*cost (δ/24) from rfl,mul_assoc (largeCost C δ)]
  have he : exp ((1-δ/4)*log X+δ/8*log X) ≤ X*exp (-(δ/16)*log D) := by
    conv => rhs; lhs; rw [← exp_log hx]
    rw [← exp_add,exp_le_exp]
    nlinarith
  exact mul_le_mul_of_nonneg_left he (by unfold largeCost; positivity)

end Tail

end BeyondBox.Pairs
