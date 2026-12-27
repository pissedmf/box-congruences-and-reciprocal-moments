module

public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The duplication limit and its error
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Green

/-- A bounded sequence of one-step defects for iterates of a homogeneous
quartic. The first argument is the log norm before any duplication. -/
def potential (a : ℝ) (u : ℕ → ℝ) : ℝ :=
  a + ∑' k : ℕ, ((1:ℝ)/4)^(k+1) * u k

lemma summable {u : ℕ → ℝ} {C : ℝ} (h : ∀ k, |u k| ≤ C) :
    Summable fun k : ℕ => ((1:ℝ)/4)^(k+1) * u k := by
  have hs := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/4)
    (by norm_num)).mul_right (C/4)
  refine Summable.of_norm_bounded hs fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((1:ℝ)/4)^(k+1))]
  refine (mul_le_mul_of_nonneg_left (h k) (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

lemma finite (A u : ℕ → ℝ) (h : ∀ k, A (k+1) = 4 * A k + u k) (n : ℕ) :
    ((1:ℝ)/4)^n * A n =
      A 0 + ∑ k ∈ range n, ((1:ℝ)/4)^(k+1) * u k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, h n, pow_succ]
    ring

theorem limit {C : ℝ} (A u : ℕ → ℝ) (h : ∀ k, A (k+1) = 4 * A k + u k)
    (hb : ∀ k, |u k| ≤ C) :
    Tendsto (fun n => ((1:ℝ)/4)^n * A n) atTop (𝓝 (potential (A 0) u)) := by
  simp_rw [finite A u h]
  exact tendsto_const_nhds.add (summable hb).hasSum.tendsto_sum_nat

lemma scale (a b : ℝ) (u : ℕ → ℝ) :
    potential (a+b) u = b + potential a u := by
  unfold potential
  ring

lemma bound {C : ℝ} (a : ℝ) {u : ℕ → ℝ} (h : ∀ k, |u k| ≤ C) :
    |potential a u - a| ≤ C/3 := by
  have h0 : 0 ≤ (1:ℝ)/4 := by norm_num
  have h1 : (1:ℝ)/4 < 1 := by norm_num
  have hs := (summable_geometric_of_lt_one h0 h1).mul_left (C/4)
  have hi (k : ℕ) : ‖((1:ℝ)/4)^(k+1) * u k‖ ≤ C/4 * ((1:ℝ)/4)^k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 (k+1))]
    refine (mul_le_mul_of_nonneg_left (h k) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring
  have hu := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hi hs
  rw [potential, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hu).trans ((hu.tsum_le_tsum hi hs).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  ring

end Green

end BeyondBox.TwistParameters
