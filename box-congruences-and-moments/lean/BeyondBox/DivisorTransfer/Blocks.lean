module

public import BeyondBox.DivisorTransfer.Optimal

/-!
# Dyadic blocks of the positive hyperbola
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- The height in a positive column, extended at zero to preserve monotonicity. -/
def height (N i : ℕ) := N / max i 1

theorem decreasing (N : ℕ) : Antitone (height N) :=
  fun _ _ h => Nat.div_le_div_left (max_le_max_right _ h) (by omega)

omit [NeZero q] in
theorem dyadic (f : ZMod q → ℝ) (g : ℕ → ℕ) (m : ℕ) :
    stairs f g 1 (2^m-1) 0 = ∑ i ∈ range m, stairs f g (2^i) (2^i) 0 := by
  induction m with
  | zero => simp [stairs]
  | succ m ih =>
    have h : 1 ≤ (2:ℕ)^m := one_le_pow₀ (by decide)
    rw [sum_range_succ, ← ih, pow_succ,mul_two,
      show (2:ℕ)^m+2^m-1 = (2^m-1)+2^m by omega, stairs_add,Nat.add_sub_of_le h]

theorem area_block (N i q : ℕ) :
    area q (2^i) 0 (height N (2^i)) ≤ (N:ℝ)/q := by
  have h : 1 ≤ (2:ℕ)^i := one_le_pow₀ (by decide)
  rw [area,height,Nat.sub_zero,max_eq_left h]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self N (2^i)))
    (Nat.cast_nonneg q)

variable {f : ZMod q → ℝ}

omit [NeZero q] in
theorem block_bound (hv : Variation f D) (hw : Uniform f D Z)
    (hd : 0 ≤ D) (hz : 1 ≤ Z) (hq : 1 ≤ q) (hN : q ≤ N) (i : ℕ) :
    |stairs f (height N) (2^i) (2^i) 0| ≤
      D * (8*(1+log N) * (Z*√((N:ℝ)/q))) := by
  obtain ⟨hL,hL'⟩ := length_range hq hN
  obtain ⟨k,hb,hc⟩ := stopping hL
  have he : area q (2^i) 0 (height N (2^i)) ≤ (√((N:ℝ)/q))^2 := by
    rw [sq_sqrt (by positivity)]
    exact area_block _ _ _
  refine (descend hv hw hd (zero_le_one.trans hz) (decreasing N)
    (Nat.zero_le _) le_rfl k).trans ?_
  apply mul_le_mul_of_nonneg_left _ hd
  refine (cost_optimized hz hL he hb hc).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [depth_bound (hb.trans hL')])
    (mul_nonneg (zero_le_one.trans hz) (sqrt_nonneg _))

end BeyondBox.DivisorTransfer
