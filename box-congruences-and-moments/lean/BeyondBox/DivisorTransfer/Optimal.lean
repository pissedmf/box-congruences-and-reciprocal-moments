module

public import BeyondBox.DivisorTransfer.Descent

/-!
# Stopping the subdivision at the square root scale
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- A dyadic stopping depth for L = √(N/q). -/
theorem stopping (h : 1 ≤ L) :
    ∃ k : ℕ, (2:ℝ)^k ≤ L ∧ L ≤ 2^(k+1) := by
  have hl : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by simpa using h)
  refine ⟨Nat.log 2 ⌊L⌋₊, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊L⌋₊ ≠ 0) :
      (2:ℝ)^Nat.log 2 ⌊L⌋₊ ≤ (⌊L⌋₊:ℝ)) (Nat.floor_le (by linarith))
  have h' := (Nat.floor_lt (by linarith : 0 ≤ L)).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊L⌋₊)
  push_cast at h'
  exact h'.le

theorem cost_optimized (hz : 1 ≤ Z) (hl : 1 ≤ L) (he : H ≤ L^2)
    (hb : (2:ℝ)^k ≤ L) (hc : L ≤ (2:ℝ)^(k+1)) :
    cost k Z H ≤ 4*((k:ℝ)+1)*(Z*L) := by
  have hZ : 0 ≤ Z := by linarith
  have hL : 0 ≤ L := by linarith
  have ht : L ≤ Z*L := le_mul_of_one_le_left hL hz
  have hv : H/2^k ≤ 2*L := by
    rw [div_le_iff₀ (by positivity)]
    rw [pow_succ] at hc
    nlinarith
  have hx := mul_le_mul_of_nonneg_left (sqrt_le_left hL |>.mpr he) hZ
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add (hb.trans ht) hx)
    (by positivity : (0:ℝ) ≤ k+1)
  unfold cost
  linarith only [h₁,ht,hv,show 0 ≤ (k:ℝ)*(Z*L) by positivity]

theorem depth_bound (h : (2:ℝ)^k ≤ N) : (k:ℝ)+1 ≤ 2*(1+log N) := by
  have he := log_le_log (by positivity) h
  rw [log_pow] at he
  have h₂ : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k)]

omit [NeZero q] in
theorem length_range (hq : 1 ≤ q) (hN : q ≤ N) :
    1 ≤ √((N:ℝ)/q) ∧ √((N:ℝ)/q) ≤ (N:ℝ) := by
  have hq' : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr hq
  have hN' : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr (hq.trans hN)
  constructor
  · exact Real.one_le_sqrt.mpr ((one_le_div (by positivity)).mpr (Nat.cast_le.mpr hN))
  · rw [sqrt_le_left (by positivity)]
    exact le_trans (div_le_self (by positivity) hq') (by nlinarith)

end BeyondBox.DivisorTransfer
