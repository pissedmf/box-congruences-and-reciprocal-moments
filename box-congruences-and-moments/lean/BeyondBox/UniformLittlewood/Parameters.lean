module

public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# C10. Binary window lengths and the logarithmic scale of the sparse estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

/-- Number of binary refinements per window. -/
def width (d n : ℕ) : ℕ := 8*(d+4)*(Nat.log 2 n+1)

theorem width_large (d n : ℕ) : 8 ≤ width d n := by
  unfold width
  nlinarith

theorem width_mono (d : ℕ) : Monotone (width d) :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right h))

def stageHeight (j : ℕ) : ℕ := 2^(3^j : ℕ)

def classes (d j : ℕ) : ℕ := (3^j+1)^d

def tolerance (d j : ℕ) : ℝ :=
  1 / (4096 * (classes d j : ℝ) * (16*((d:ℝ)+4)*((j:ℝ)+1)))

theorem tolerance_pos (d j : ℕ) : 0 < tolerance d j := by
  unfold tolerance classes
  positivity

theorem tolerance_small (d j : ℕ) : tolerance d j ≤ 1 := by
  have h : 1 ≤ (classes d j : ℝ) := by
    exact_mod_cast (show 0 < classes d j by unfold classes; positivity)
  unfold tolerance
  rw [div_le_one (by positivity)]
  exact one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) d]) (by simp))

variable {d n j t : ℕ}

/-- The disjoint bands correspond to cofactors from 1 through the height. -/
def band (j k : ℕ) : Prop := 3^j ≤ k ∧ k ≤ 2*3^j

theorem band_unique {i k : ℕ} (hi : band i k) (hj : band j k) : i = j := by
  have hl {a b : ℕ} (ha : band a k) (hb : band b k) : b ≤ a := by
    by_contra! h
    have hh := (Nat.pow_le_pow_right (by decide : 0 < 3) h).trans hb.1
    rw [pow_succ] at hh
    have : 0 < 3^a := by positivity
    have hka := ha.2
    omega
  exact le_antisymm (hl hj hi) (hl hi hj)

private theorem two_mul_le {m : ℕ} (h : 0 < m) : 2*m ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

theorem width_cost (hn : 8*(d+4) ≤ n) (ht : t < width d n) (hb : band j (n+t)) :
    4096 * classes d j * width d n ≤ 2^(width d n) := by
  let r := Nat.log 2 n + 1
  let a := 4*(d+4)*r
  have hr : 0 < r := Nat.succ_pos _
  have ha : 0 < a := by unfold a; positivity
  have he : width d n = 2*a := by unfold a r width; ring
  have hrn : r ≤ n := Nat.log_lt_self 2 (by omega)
  have h₁ : t < n*n := ht.trans_le (Nat.mul_le_mul hn hrn)
  have h₂ : 3^j+1 ≤ (n+1)^2 := by nlinarith [hb.1]
  have h₃ : n+1 ≤ 2^r := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have hc : classes d j ≤ 2^(r*2*d) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (h₂.trans (Nat.pow_le_pow_left h₃ _)) d
  have hf : 4096 * classes d j ≤ 2^a := by
    calc
      _ ≤ 2^12 * 2^(r*2*d) := Nat.mul_le_mul_left _ hc
      _ ≤ 2^a := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold a; nlinarith)
  rw [he, two_mul a, pow_add]
  exact Nat.mul_le_mul hf (by rw [← two_mul]; exact two_mul_le ha)

theorem width_bound (hb : band j (n+t)) : width d n ≤ 16*(d+4)*(j+1) := by
  have hh : n ≤ 2^(2*j+1) := by
    rw [pow_succ,pow_mul]
    have hh' : 3^j ≤ (2^2)^j := Nat.pow_le_pow_left (by decide) j
    nlinarith [hb.2]
  have hlog := Nat.log_mono_right (b := 2) hh
  rw [Nat.log_pow (by decide)] at hlog
  unfold width
  nlinarith [Nat.mul_le_mul_left (d+4) hlog]

theorem tolerance_cost (hb : band j (n+t)) :
    4096 * (classes d j : ℝ) * width d n * tolerance d j ≤ 1 := by
  have h : (width d n:ℝ) ≤ 16*((d:ℝ)+4)*((j:ℝ)+1) := by
    exact_mod_cast width_bound (d := d) hb
  unfold tolerance
  have hc : 0 < (classes d j:ℝ) := by unfold classes; positivity
  rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end BeyondBox.UniformLittlewood
