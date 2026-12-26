module

public import BeyondBox.Tail.Middle

/-!
# Choosing the sieve depth uniformly in the small groups
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

def root (D : ℝ) := exp (log D/8)

theorem eighth (h : 1 ≤ D) : 1 ≤ root D ∧ (root D)^8 = D := by
  rw [root,← exp_natCast_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num),exp_log
    (zero_lt_one.trans_le h)]
  exact ⟨one_le_exp (by linarith [log_nonneg h]),rfl⟩

variable {y : ℝ}

theorem damping (hy : 1 ≤ y) : exp (-(32*y)) ≤ 1/(y^8)^4 := by
  have hp := zero_lt_one.trans_le hy
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_div
    (by norm_num) (by positivity),log_one,log_pow,log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos hp]

theorem choose_order :
    ∀ᶠ X : ℝ in atTop, ∀ D, 1 ≤ D → exp (4/5*log D) ≤ log X →
      ∃ k : ℕ, Even k ∧ 3*(log (100*(root D)^6)+2) ≤ k*log 2 ∧
        D * root D * exp (k*(100*(root D)^6)) ≤ X := by
  have hh := eventually_clock.eventually
    ((eventually_ge_atTop (1:ℝ)).and
      (Size.large (C := 30000000) (δ := 1) (by norm_num)))
  filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with X h hx
  intro D hd he
  let q := clock X
  change 1 ≤ q ∧ 30000000*q*Y q ≤ 1*L q at h
  have hq := h.1
  have hl : L q = log X := by
    rw [show X = N q from (recover hx).symm,N,log_exp]
  rw [← hl,L,exp_le_exp] at he
  have hi : (root D)^6 ≤ Y q := by
    rw [root,Y,← exp_natCast_mul,Nat.cast_ofNat,exp_le_exp]
    linarith
  have hy : 1 ≤ Y q := one_le_exp (by linarith)
  have hp := zero_lt_one.trans_le hd
  have hr := (eighth hd).1
  refine ⟨Size.order q,even_order q,deep hq ?_,?_⟩
  · rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat,root,log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  rw [← log_le_log_iff (by positivity) (by linarith),log_mul (by positivity) (by positivity),
    log_mul hp.ne' (by positivity),log_exp,← hl]
  have hu : (Size.order q:ℝ)*(100*root D^6) ≤ 200000*q*(100*Y q) := by
    exact mul_le_mul (Size.volume (by linarith)) (by gcongr) (by positivity) (by nlinarith)
  have hv : q ≤ q*Y q := le_mul_of_one_le_right (by linarith) hy
  rw [root,log_exp] at ⊢
  unfold root at hu
  linarith [h.2]

end Tail

end BeyondBox.Pairs
