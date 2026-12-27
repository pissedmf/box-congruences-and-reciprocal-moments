module

public import BeyondBox.CubicWeights.Block

/-!
# Piecewise linear tents and their discrete derivatives
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicWeights

open CubicFourier

def hinge (x : ℝ) := max 0 x

theorem tent_expand {B : ℝ} (h : 0 < B) (x : ℝ) :
    tent B x * B = hinge (x+B) + hinge (x-B) - 2 * hinge x := by
  unfold tent hinge
  rw [max_mul_of_nonneg _ _ h.le, zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ h.ne']
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem hinge_step (x : ℝ) :
    -1 ≤ hinge (x-1) - hinge x ∧ hinge (x-1) - hinge x ≤ 0 := by
  simp only [hinge,max_def]
  split_ifs <;> constructor <;> linarith

def bend (x : ℝ) := hinge (x-2) - 2 * hinge (x-1) + hinge x

theorem bend_range (x : ℝ) : 0 ≤ bend x ∧ bend x ≤ 1 := by
  simp only [bend,hinge,max_def]
  split_ifs <;> constructor <;> linarith

theorem bend_support {x : ℝ} (h : bend x ≠ 0) : 0 < x ∧ x < 2 := by
  constructor
  · by_contra! he
    apply h
    simp [bend,hinge,max_eq_left he,max_eq_left (by linarith : x - 1 ≤ 0),
      max_eq_left (by linarith : x - 2 ≤ 0)]
  · by_contra! he
    apply h
    rw [bend,hinge,hinge,hinge,max_eq_right (by linarith : 0 ≤ x-2),
      max_eq_right (by linarith : 0 ≤ x-1),max_eq_right (by linarith : 0 ≤ x)]
    ring

theorem bend_bound (S : Finset ℤ) (A : ℝ) : ∑ n ∈ S, bend ((n : ℝ) - A) ≤ 2 := by
  let T : Finset ℤ := {⌊A⌋ + 1,⌊A⌋ + 2}
  have hm (i : ℤ) (h : bend ((i : ℝ) - A) ≠ 0) : i ∈ T := by
    obtain ⟨h₁,h₂⟩ := bend_support h
    have e₁ : ⌊A⌋ < i := by
      have e : (⌊A⌋ : ℝ) < i := by linarith [Int.floor_le A]
      exact_mod_cast e
    have e₂ : i < ⌊A⌋ + 3 := by
      have e : (i : ℝ) < (⌊A⌋ : ℝ) + 3 := by linarith [Int.lt_floor_add_one A]
      exact_mod_cast e
    simp only [T,mem_insert,mem_singleton]
    omega
  have hn : #T ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  calc
    _ = ∑ i ∈ S ∩ T, bend ((i : ℝ) - A) := by
      symm
      refine sum_subset inter_subset_left (fun i hi hi' => ?_)
      exact Classical.byContradiction fun h => hi' (mem_inter.mpr ⟨hi,hm i h⟩)
    _ ≤ ∑ _i ∈ S ∩ T, (1 : ℝ) := sum_le_sum fun _ _ => (bend_range _).2
    _ = (#(S ∩ T) : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (card_le_card inter_subset_right).trans hn

theorem first_bound {L r : ℝ} (hr : 0 < r) (hl : 0 < L) (A : ℝ) (n : ℤ) :
    ‖backward (seq A L r) n‖ * L ≤ 4/r := by
  let B := r * L
  let x := (n : ℝ) - A
  have hb : 0 < B := mul_pos hr hl
  have h : |tent B (x-1) - tent B x| * B ≤ 4 := by
    rw [show |tent B (x-1) - tent B x| * B = |(tent B (x-1) - tent B x) * B| by
      rw [abs_mul,abs_of_pos hb], sub_mul, tent_expand hb, tent_expand hb,
      show x - 1 + B = x + B - 1 by ring, show x - 1 - B = x - B - 1 by ring]
    apply abs_le.mpr
    constructor <;> linarith [hinge_step (x+B), hinge_step (x-B), hinge_step x]
  rw [backward, seq, seq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Int.cast_sub, Int.cast_one, show (n : ℝ) - 1 - A = x - 1 by unfold x; ring, le_div_iff₀ hr]
  rwa [mul_assoc, mul_comm L r]

theorem second_single {B : ℝ} (hb : 0 < B) (x : ℝ) :
    |(tent B (x-2) - tent B (x-1)) - (tent B (x-1) - tent B x)| * B ≤
    bend (x+B) + bend (x-B) + 2 * bend x := by
  have h : ((tent B (x-2) - tent B (x-1)) - (tent B (x-1) - tent B x)) * B =
      bend (x+B) + bend (x-B) - 2 * bend x := by
    simp only [sub_mul,tent_expand hb,bend,
      show x - 1 + B = x + B - 1 by ring, show x - 1 - B = x - B - 1 by ring,
      show x - 2 + B = x + B - 2 by ring, show x - 2 - B = x - B - 2 by ring]
    ring
  have h' := congrArg abs h
  rw [abs_mul, abs_of_pos hb] at h'
  rw [h']
  exact abs_le.mpr (by constructor <;>
    linarith [(bend_range (x+B)).1,(bend_range (x-B)).1,(bend_range x).1])

theorem second_bound {L r : ℝ} (hr : 0 < r) (hl : 0 < L) (A : ℝ) (S : Finset ℤ) :
    (∑ n ∈ S, ‖backward (backward (seq A L r)) n‖) * L ≤ 8/r := by
  let B := r * L
  have hb : 0 < B := mul_pos hr hl
  have h (n : ℤ) : ‖backward (backward (seq A L r)) n‖ * B ≤
      bend (n - (A-B)) + bend (n - (A+B)) + 2 * bend (n - A) := by
    simp only [backward,seq,← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Int.cast_sub,Int.cast_one]
    rw [show (n : ℝ) - 1 - 1 - A = (n : ℝ) - A - 2 by ring,
      show (n : ℝ) - 1 - A = (n : ℝ) - A - 1 by ring,
      show (n : ℝ) - (A - B) = (n : ℝ) - A + B by ring,
      show (n : ℝ) - (A + B) = (n : ℝ) - A - B by ring]
    exact second_single hb _
  rw [le_div_iff₀ hr, mul_assoc, mul_comm L r, sum_mul]
  refine (sum_le_sum (s := S) (fun n _ => h n)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  linarith [bend_bound S (A-B),bend_bound S (A+B),bend_bound S A]

end BeyondBox.CubicWeights
