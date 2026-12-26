module

public import BeyondBox.Drift.Positive

/-!
# A rational approximation for each scale above the small-denominator cutoff
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

variable {p w : ℕ × ℕ}

variable {α s c δ ρ ε N : ℝ} {P : ℕ → Prop} {r : ℚ}

open Limit

theorem severity_rewrite (α : ℝ) (r : ℚ) :
    severity α r = (r.den:ℝ)^2 * |α*r.den-r.num| := by
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [severity,Rat.cast_def,sub_div' hp.ne',abs_div,abs_of_pos hp]
  field_simp

theorem above (h : 1 < severity α r) (hz : 1 ≤ Z)
    (hr : |α*r.den-r.num| ≤ 1/Z^399) :
    Z^199 ≤ r.den := by
  have hp := zero_lt_one.trans_le hz
  rw [severity_rewrite] at h
  have hi := h.trans_le (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),one_mul] at hi
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hz (by decide : 199*2 ≤ (399:ℕ))).trans hi.le

theorem choose_fraction (hi : Irrational α) (h : Regular α) (K : ℝ) :
    ∀ᶠ Z : ℝ in atTop, ∃ r : ℚ, Z^199 ≤ r.den ∧ (r.den:ℝ) ≤ Z^399 ∧
      |α*r.den-r.num| ≤ 1/Z^399 ∧ K*g r.den^3 < severity α r := by
  have hk : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨D,hD⟩ := eventually_atTop.mp (eventually_comap.mp (h _ hk))
  have ht := tendsto_pow_atTop (α:=ℝ) (by decide : 399 ≠ 0)
  filter_upwards [ht.eventually (escape hi D),eventually_ge_atTop (1:ℝ)] with Z hh hz
  obtain ⟨r,hr,he⟩ := approximate α (one_le_pow₀ hz (n:=399))
  have hs := hD _ (hh r he) r rfl
  have hg := one_le_pow₀ (gone r.den_pos) (n:=3)
  have hy := one_le_mul_of_one_le_of_one_le (le_max_left 1 K) hg
  exact ⟨r,above (hy.trans_lt hs) hz he,hr,he,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hg)).trans_lt hs⟩

theorem divisor_limit : ∀ᶠ Z : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Z^202 →
    (q.divisors.card:ℝ) ≤ Z := by
  filter_upwards [tendsto_sqrt_atTop.eventually (eventually_ge_atTop (Tail.cost (1/404))),
    eventually_gt_atTop (0:ℝ)] with Z hZ hz
  intro q hq he
  have hi := Tail.pointwise hq (by norm_num : (0:ℝ) < 1/404) (by norm_num)
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  have hj : exp (1/404*log q) ≤ √Z := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_sqrt hz.le]
    have hh := log_le_log hp he
    rw [log_pow] at hh
    norm_num at hh
    linarith
  exact hi.trans ((mul_le_mul hZ hj (exp_pos _).le (sqrt_nonneg _)).trans_eq (mul_self_sqrt hz.le))

end Drift

end BeyondBox.Pairs
