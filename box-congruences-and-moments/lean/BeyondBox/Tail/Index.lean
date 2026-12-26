module

public import BeyondBox.Tail.Reduction

/-!
# Exponential grouping of the row discrepancies and the common factor
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

variable {E F k K u c : ℝ} {n i : ℕ} {S : Finset ℕ}

def error (r : ℚ) (u l : ℝ) (n i : ℕ) :=
  |count ((r:ℝ)*i) u l n - n*l|

def first (k : ℝ) (p : ℕ × ℕ) := exp (k+p.1)

def second (p : ℕ × ℕ) := exp (p.2:ℝ)

def Valid (X C A B k : ℝ) (r : ℚ) (i : ℕ) (z : ℝ) (p : ℕ × ℕ) (v : Point) (f : ℕ) :=
  z ≤ 24*first k p ∧ (f:ℝ) ≤ 3*second p ∧ 0 < f ∧ v.x*f = i ∧
  In (r:ℝ) (A/second p) (B/first k p) (gap C X (first k p*second p)) v

theorem layer (he : exp k ≤ E) : ∃ j : ℕ, exp (k+j) ≤ E ∧ E ≤ 3*exp (k+j) := by
  have hp := (exp_pos _).trans_le he
  have hu := (le_log_iff_exp_le hp).mpr he
  let j := ⌊log E-k⌋₊
  refine ⟨j,(le_log_iff_exp_le hp).mp ?_,?_⟩
  · have ht : (j:ℝ) ≤ log E-k := Nat.floor_le (by linarith)
    linarith
  have ht : log E-k < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : E ≤ exp (1+(k+j)) := (log_le_iff_le_exp hp).mp (by linarith)
  rw [exp_add] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) (exp_pos _).le)

theorem assign (ha : (i:ℝ) ≤ A) (hb : (n:ℝ) ≤ B) (hi : 0 < i)
    (hx : 0 < X) (hc : 0 < c) (hu : c ≤ C) (hc' : c ≤ X) (hk : 0 ≤ k)
    (hh : 8*exp k < error r u (c/X) n i) :
    ∃ p v f, Valid X C A B k r i (error r u (c/X) n i) p v f := by
  obtain ⟨j,hj,hj'⟩ := layer (show exp k ≤ error r u (c/X) n i/8 by linarith)
  have he : 1 ≤ exp (k+j) := one_le_exp (by positivity)
  have ht : 7*exp (k+j) < error r u (c/X) n i := by linarith
  obtain ⟨b,hd,hb'⟩ := short he (by positivity : 0 < c/X) ((div_le_one hx).mpr hc') ht
  have hf : 0 < factor i b := Nat.gcd_pos_of_pos_left _ hi
  obtain ⟨m,hm,hm'⟩ := layer (show exp 0 ≤ factor i b by rw [exp_zero]; exact_mod_cast hf)
  rw [zero_add] at hm hm'
  refine ⟨(j,m),reduce i b,factor i b,?_,hm',hf,recover_row i b,?_⟩
  · change error r u (c/X) n i ≤ 24*exp (k+j)
    linarith
  exact reduced_point hi ha hu hx (exp_pos (k+j)) (exp_pos m)
    (hd.trans (div_le_div_of_nonneg_right hb (exp_pos _).le)) hb' hm

end Tail

end BeyondBox.Pairs
