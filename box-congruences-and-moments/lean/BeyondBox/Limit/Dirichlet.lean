module

public import BeyondBox.Limit.Exponent

/-!
# Approximating an irrational rotation at every sufficiently large real scale
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {κ : ℝ}

theorem locate (hκ : 1 < κ) (h : (1+2*δ)*(κ-1) ≤ 2-δ)
    (hd : 0 < δ) (hx : 1 ≤ X)
    (hu : exp ((2-δ)*log X) ≤ exp ((κ-1)*log r.den))
    (hv : r.den ≤ exp ((2-δ)*log X)) :
    Window X δ r ∧ exp ((1+2*δ)*log X) ≤ r.den := by
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hx' := zero_lt_one.trans_le hx
  rw [exp_le_exp] at hu
  have hh : exp ((1+2*δ)*log X) ≤ r.den := by
    rw [← log_le_log_iff (exp_pos _) hp,log_exp]
    apply le_of_mul_le_mul_left _ (show 0 < κ-1 by linarith)
    linarith [mul_le_mul_of_nonneg_right h (log_nonneg hx)]
  refine ⟨⟨?_,?_⟩,hh⟩
  · refine le_trans ?_ hh
    conv => lhs; lhs; rw [← exp_log hx']
    rw [← exp_add,exp_le_exp]
    nlinarith [log_nonneg hx]
  refine (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans_eq ?_
  rw [← exp_add,show (2-δ)*log X+δ*log X=log X+log X by ring,exp_add,exp_log hx',sq]

theorem precise (hx : 0 < X) (h : exp ((1+2*δ)*log X) ≤ r.den)
    (hr : |α*r.den-r.num| ≤ 1/exp ((2-δ)*log X)) :
    |α-(r:ℝ)| * X^3 ≤ exp (-δ*log X) := by
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def,sub_div' hp.ne',abs_div,abs_of_pos hp]
  refine le_trans (b := 1/exp ((2-δ)*log X)/exp ((1+2*δ)*log X)*X^3) ?_ ?_
  · exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right hr hp.le).trans (div_le_div_of_nonneg_left (by positivity) (exp_pos _) h)) (by positivity)
  rw [← div_mul_eq_div_div,← exp_add,one_div,← exp_neg]
  conv => lhs; rhs; lhs; rw [← exp_log hx]
  rw [← exp_natCast_mul,← exp_add,Nat.cast_ofNat]
  exact le_of_eq (by congr 1; ring)

def constant (α : ℝ) (_ : ℝ) (β : ℝ) := β = α

theorem Below.near (h : Below α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ Near (constant α) δ := by
  obtain ⟨hi,κ,hκ,hu,hc⟩ := h
  let δ := (3-κ)/8
  have hd : 0 < δ := by unfold δ; linarith
  have hl : δ ≤ 1/2 := by unfold δ; linarith
  have hs : (1+2*δ)*(κ-1) ≤ 2-δ := by
    unfold δ
    nlinarith [sq_nonneg (3-κ)]
  refine ⟨δ,hd,hl,?_⟩
  intro ε he
  have ha := tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop
    (show 0 < 2-δ by linarith))
  have hb := tendsto_exp_atBot.comp (tendsto_log_atTop.const_mul_atTop_of_neg
    (show -δ < 0 by linarith))
  filter_upwards [eventually_ge_atTop (1:ℝ),ha.eventually (lower hi hc),
    hb.eventually (gt_mem_nhds he)] with X hx hh ht
  rintro β (rfl : β = α)
  have hq := one_le_exp (mul_nonneg (by linarith : 0 ≤ 2-δ) (log_nonneg hx))
  obtain ⟨r,hr,hr'⟩ := approximate β hq
  obtain ⟨hw,hp⟩ := locate hκ hs hd hx (hh _ hr') hr
  exact ⟨r,hw,(precise (zero_lt_one.trans_le hx) hp hr').trans (le_of_lt ht)⟩

theorem irrational (m : Mertens) (a : Tail.Mean) (h : Below α) : Law (constant α) := by
  obtain ⟨δ,hd,hl,hδ⟩ := h.near
  exact law m a hd hl hδ

end Limit

end BeyondBox.Pairs
