module

public import BeyondBox.MovingSupports.Window
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# An unconditional supply of primes between two powers
-/

@[expose] public section


noncomputable section

open Finset Filter Real Chebyshev
open scoped Classical Topology

namespace BeyondBox.MovingSupports

private def W (x : ℝ) := ∑ p ∈ primesTo x, weight p

private theorem included {x y : ℝ} (h : x ≤ y) : primesTo x ⊆ primesTo y :=
  filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.floor_mono h)))

private theorem W_mono : Monotone W := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg (included h)
    fun _ hp _ ↦ weight_nn (mem_filter.mp hp).2

private theorem theta_sum (x : ℝ) : theta x = ∑ p ∈ primesTo x, log p := by
  rw [theta_eq_sum_Icc,primesTo]
  have h : Icc 0 ⌊x⌋₊ = range (⌊x⌋₊+1) := by ext p; simp
  rw [h]

/-- One multiplicative interval contributes at least one fifth. -/
private theorem block_mass :
    ∀ᶠ x : ℝ in atTop, W x + 1/5 ≤ W ((4/3)*x) := by
  have hlo : ∀ᶠ y : ℝ in atTop, 99/100 < theta y / y :=
    tendsto_theta_div_atTop.eventually (Ioi_mem_nhds (by norm_num))
  have hhi : ∀ᶠ x : ℝ in atTop, theta x / x < 101/100 :=
    tendsto_theta_div_atTop.eventually (Iio_mem_nhds (by norm_num))
  have hmul : Tendsto (fun x : ℝ ↦ 4/3*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop 0,hhi,hmul.eventually hlo] with x hx hu hl
  let y := 4/3*x
  have hy : 0 < y := by unfold y; positivity
  have hs : primesTo x ⊆ primesTo y := included (by unfold y; linarith)
  have hbound : 1/5*y ≤ theta y - theta x := by
    have h1 : 99/100 * y < theta y := (lt_div_iff₀ hy).mp hl
    have h2 := (div_lt_iff₀ hx).mp hu
    unfold y at h1 ⊢
    linarith
  have h : 1/5*y ≤ (W y - W x)*y := by
    unfold W
    rw [← sum_sdiff_eq_sub hs,sum_mul]
    rw [theta_sum,theta_sum,← sum_sdiff_eq_sub hs] at hbound
    refine hbound.trans (sum_le_sum fun p hp ↦ ?_)
    obtain ⟨hpr,hpy⟩ := (mem_primesTo hy.le).mp (Finset.mem_sdiff.mp hp).1
    have h0 : (p:ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    exact le_trans (le_of_eq (div_mul_cancel₀ _ h0).symm)
      (mul_le_mul_of_nonneg_left hpy (weight_nn hpr))
  exact le_sub_iff_add_le'.mp (le_of_mul_le_mul_right h hy)

private theorem blocks {x B : ℝ} (hx : 0 < x) (hb : B ≤ x)
    (h : ∀ y ≥ B, W y + 1/5 ≤ W (4/3*y)) (n : ℕ) :
    W x + (n:ℝ)/5 ≤ W ((4/3)^n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : x ≤ (4/3)^n*x :=
      le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num))
    rw [pow_succ',mul_assoc]
    push_cast
    linarith [h _ (hb.trans hu)]

/-- Mathlib's weak prime number theorem supplies the full logarithmic
weight needed for selection. Take floor(3L) blocks of ratio 4/3, where
L is the logarithmic length of the original interval. -/
theorem prime_mass {X : ℕ → ℝ} {a b : ℝ} (hx : Tendsto X atTop atTop)
    (ha : 0 < a) (hb : a < b) :
    ∀ᶠ i in atTop, (b-a)/2 * log (X i) ≤ ∑ p ∈ window (X i) a b, weight p := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp block_mass
  have hf := ((tendsto_rpow_atTop ha).comp hx).eventually_ge_atTop B
  have hl := (tendsto_log_atTop.comp hx).eventually_ge_atTop (2/(b-a))
  filter_upwards [hf,hl,hx.eventually_gt_atTop 1] with i hi hℓ hi'
  have h0 := zero_lt_one.trans hi'
  let L := (b-a)*log (X i)
  have hL : 2 ≤ L := (div_le_iff₀' (sub_pos.mpr hb)).mp hℓ
  let n := ⌊3*L⌋₊
  have hlo : (b-a)/2 * log (X i) ≤ (n:ℝ)/5 := by
    have hh : 3*L < (n:ℝ)+1 := Nat.lt_floor_add_one _
    unfold L at hL hh
    linarith
  have hmax : (n:ℝ) * log (4/3) ≤ L := by
    have hh : (n:ℝ) ≤ 3*L := Nat.floor_le (by linarith)
    have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)]
  have h₁ : 0 < X i ^ a := rpow_pos_of_pos h0 _
  have h₂ : 0 < X i ^ b := rpow_pos_of_pos h0 _
  have hsize : (4/3)^n * X i ^ a ≤ X i ^ b := by
    apply (log_le_log_iff (by positivity) h₂).mp
    rw [log_mul (by positivity) h₁.ne',log_pow, log_rpow h0,log_rpow h0]
    unfold L at hmax
    linarith
  have hs := included (rpow_le_rpow_of_exponent_le hi'.le hb.le)
  rw [window,sum_sdiff_eq_sub hs]
  change _ ≤ W _ - W _
  exact hlo.trans (le_sub_iff_add_le'.mpr ((blocks h₁ hi hB n).trans (W_mono hsize)))

end BeyondBox.MovingSupports

end
