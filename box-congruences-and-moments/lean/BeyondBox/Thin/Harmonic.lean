module

public import BeyondBox.Thin.Least

/-!
# A logarithmic sum of ratios from first-prime avoidance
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

theorem harmonic (n : ℕ) : ∑ i ∈ range n, (1:ℝ)/(1+i) ≤ 2 * log (1+n) := by
  let f (i : ℕ) := log (1+i)
  have ha (i : ℕ) (_ : i ∈ range n) :
      (1:ℝ)/(1+i) ≤ 2 * (f (i+1) - f i) := by
    have h := log_le_sub_one_of_pos (show (0:ℝ)<(1+i)/(1+(i+1)) by positivity)
    rw [log_div (by positivity) (by positivity)] at h
    have he : (1:ℝ)/(1+i) ≤ 2*(1-(1+i)/(1+(i+1))) := by
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    unfold f
    rw [Nat.cast_succ]
    linarith
  have hh := sum_le_sum ha
  rw [← mul_sum,sum_range_sub f] at hh
  simpa [f] using hh

def ratio (U : ℝ) (i : ℕ) := U/(U+i)

theorem ratios (hu : 1 ≤ U) (hv : 1 ≤ V) (hj : 1 ≤ J) (hl : log V ≤ J) :
    ∑ i ∈ range ⌈V⌉₊, ratio U i ≤ 6*U*J := by
  have hp := zero_lt_one.trans_le hu
  have ht := zero_lt_one.trans_le hv
  have h (i : ℕ) (_ : i ∈ range ⌈V⌉₊) : ratio U i ≤ U*(1/(1+i)) := by
    rw [ratio,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left hp.le (by positivity) (by linarith)
  have he := sum_le_sum h
  rw [← mul_sum] at he
  have hb : 1 + (⌈V⌉₊:ℝ) ≤ 3*V := by linarith [Nat.ceil_lt_add_one ht.le]
  have hc := log_le_log (by positivity) hb
  rw [log_mul (by norm_num) ht.ne'] at hc
  refine he.trans ((mul_le_mul_of_nonneg_left (harmonic _) hp.le).trans ?_)
  rw [mul_comm (6:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)])
    hp.le

def cost := 2*exp 2+1

theorem cost_pos : 0 < cost := by unfold cost; positivity

structure Depth (U V : ℝ) (n : ℕ) : Prop where
  lower : 20 ≤ U
  upper : U ≤ V
  even : Even n
  deep : 3*(log V+2) ≤ n*log 2

variable {a : ℝ}

theorem counts (m : Mertens) (h : Depth U V n) (hu : U ≤ W) (hv : W ≤ V)
    (ha : exp ((n+1)*V) ≤ a) :
    ((avoid (segmentN ⌊a⌋₊) (segment U W) 1).card:ℝ) ≤ a*(cost*(U/W)) := by
  have hp : 1 ≤ U := by linarith [h.lower]
  have hw : 0 < W := by linarith
  have ht := hw.trans_le hv
  have h₁ : exp (n*W) ≤ a*(U/W) := by
    rw [← mul_div_assoc,le_div_iff₀ hw]
    refine le_trans ?_ (le_mul_of_one_le_right ((exp_pos _).le.trans ha) hp)
    refine le_trans ?_ ha
    rw [add_mul,one_mul,exp_add]
    exact mul_le_mul (exp_le_exp.mpr (by gcongr)) (hv.trans (by linarith [add_one_le_exp V]))
      hw.le (by positivity)
  have h₂ : 3*(log W+2) ≤ n*log 2 := by linarith [h.deep,log_le_log hw hv]
  refine (sift m ((exp_pos _).trans_le ha) h.lower hu h.even h₂).trans ?_
  exact (add_le_add le_rfl h₁).trans_eq (by unfold cost; ring)

end Thin

end BeyondBox.Pairs
