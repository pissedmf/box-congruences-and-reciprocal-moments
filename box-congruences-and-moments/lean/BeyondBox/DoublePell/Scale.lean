module

public import BeyondBox.DoublePell.Signs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# Selecting odd and even powers at every sufficiently large scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

/-- Use the first degree in the geometric progression above the target. -/
theorem choose_degree {t : ℝ} (ht : 105 ≤ t) :
    ∃ h l : ℕ, Balanced h ∧ h = 2*l+1 ∧ t ≤ h ∧ (h : ℝ) ≤ 121*t := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (show 1 ≤ t/105 by linarith)
    (show (1:ℝ) < 121 by norm_num)
  let h := 105 * 11^(2*(j+1))
  have hb : Balanced h := balanced_105 (j+1)
  have he : (h : ℝ) = 105 * 121^(j+1) := by
    unfold h
    push_cast
    rw [pow_mul]
    norm_num
  obtain ⟨s,_,hs⟩ := hb
  refine ⟨h, s.sum Nat.totient, balanced_105 _, hs.symm, ?_, ?_⟩
  · rw [he]
    linarith
  · rw [he,pow_succ]
    linarith

/-- A fixed reserve of two steps absorbs the factor-size and rank constants. -/
theorem choose_even {t : ℝ} {h : ℕ} (ht : 1000 ≤ t) (h₁ : t ≤ h) (h₂ : (h : ℝ) ≤ 121*t) :
    ∃ m : ℕ, 0 < m ∧
      2*((m : ℝ)+1)*(h+1)+1 ≤ t^2 ∧
      t^2 + (h+1) ≤ 2*(m : ℝ)*h + 900*t := by
  let q := t^2/(2*((h : ℝ)+1))
  have hpos : 0 < 2*((h : ℝ)+1) := by positivity
  have hq : 3 ≤ q := (le_div_iff₀ hpos).mpr (by nlinarith)
  have hr : 3 ≤ ⌊q⌋₊ := Nat.le_floor (by norm_num; exact hq)
  let m := ⌊q⌋₊ - 2
  have he : (⌊q⌋₊ : ℝ) = m + 2 := by exact_mod_cast (show ⌊q⌋₊ = m + 2 by unfold m; omega)
  have hlow := (le_div_iff₀ hpos).mp (Nat.floor_le (show 0 ≤ q by linarith))
  have hupp := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one q)
  rw [he] at hlow hupp
  have hm : (m : ℝ) ≤ t := by
    by_contra! h
    nlinarith [mul_le_mul h.le h₁ (by linarith : 0 ≤ t) (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨m,by unfold m; omega,?_,?_⟩
  · nlinarith [Nat.cast_nonneg (α := ℝ) h]
  · nlinarith

/-- Simultaneous rank and error bounds, with an explicit subexponential factor. -/
theorem all_scales {P : ℝ} (hP : 1 < P) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ h l m : ℕ, Balanced h ∧ h = 2*l+1 ∧ 0 < m ∧
        P^(2*(m+1)*(h+1)+1) ≤ N ∧
        P^(h+1) / P^(2*m*h) ≤
          Real.exp (900 * Real.sqrt (Real.log P) * Real.sqrt (Real.log N)) / N := by
  have hpos := zero_lt_one.trans hP
  have hp := Real.log_pos hP
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (Real.exp (1000^2 * Real.log P))
  refine ⟨N₀,?_⟩
  intro N hN
  have he := hN₀.trans_le (show (N₀ : ℝ) ≤ N by exact_mod_cast hN)
  have hn := (Real.exp_pos _).trans he
  have hn' := (Real.lt_log_iff_exp_lt hn).mpr he
  let t := Real.sqrt (Real.log N / Real.log P)
  have ht : 1000 ≤ t := (Real.le_sqrt (by norm_num)
    (by apply div_nonneg _ hp.le; nlinarith)).mpr ((le_div_iff₀ hp).mpr hn'.le)
  have ht2 : t^2 * Real.log P = Real.log N := by
    have hln : 0 ≤ Real.log N := by nlinarith
    unfold t
    rw [Real.sq_sqrt (div_nonneg hln hp.le),div_mul_cancel₀ _ hp.ne']
  have ht1 : Real.sqrt (Real.log N) = t * Real.sqrt (Real.log P) := by
    rw [← ht2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith : 0 ≤ t)]
  obtain ⟨h,l,hb,hhl,h₁,h₂⟩ := choose_degree (by linarith : 105 ≤ t)
  obtain ⟨m,hm,hlo,hup⟩ := choose_even ht h₁ h₂
  refine ⟨h,l,m,hb,hhl,hm,?_,?_⟩
  · rw [← Real.log_le_log_iff (by positivity) hn,Real.log_pow]
    push_cast
    exact (mul_le_mul_of_nonneg_right hlo hp.le).trans_eq ht2
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) hn.ne',Real.log_pow,Real.log_pow,Real.log_exp,ht1]
    push_cast
    have hscale := mul_le_mul_of_nonneg_right hup hp.le
    have hsq := Real.sq_sqrt hp.le
    linear_combination hscale - ht2 - 900*t * hsq

end BeyondBox.DoublePell
