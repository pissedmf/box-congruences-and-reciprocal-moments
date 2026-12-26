module

public import BeyondBox.Dilation.Variation

/-!
# The factorization interval for a fixed product in logarithmic coordinates
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

variable {F : ℝ → ℝ} {L h s z : ℝ} {T : Finset (ℝ → ℝ)} {w : ℕ}

def left (w : ℕ) (X B : ℝ) := log w - 2*log X - B

def coord (X : ℝ) (i : ℕ) := -log X + log i

def flag (A B X : ℝ) (w i : ℕ) : ℝ :=
  if left w X B ≤ coord X i ∧ coord X i ≤ A then 1 else 0

def freq (A B X : ℝ) (w : ℕ) := ∑ i ∈ w.divisors, flag A B X w i

theorem low (A B X : ℝ) (w i : ℕ) : 0 ≤ flag A B X w i := by
  unfold flag; split <;> norm_num

theorem freq_nn (A B X : ℝ) (w : ℕ) : 0 ≤ freq A B X w :=
  sum_nonneg (fun i _ => low _ _ _ _ i)

theorem before {w : ℕ} (hx : 0 < X)
    (hw : w ∈ sample r u c X (exp (A+B))) : left w X B ≤ A := by
  obtain ⟨hp,hu⟩ := mem_Icc.mp (mem_filter.mp hw).1
  have hh := (Nat.cast_le.mpr hu).trans
    (Nat.floor_le (show 0 ≤ exp (A+B)*X^2 by positivity))
  have hl := log_le_log (show (0:ℝ) < w by exact_mod_cast (show 0 < w from hp)) hh
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow,Nat.cast_ofNat] at hl
  unfold left
  linarith

theorem flag_upper (hf : Test F) (ht : Covers (max L (left w X B)) A h F)
    (i : ℕ) :
    flag A B X w i ≤ flag L B X w i + F (coord X i) := by
  unfold flag
  split
  · rename_i hi
    split
    · exact le_add_of_nonneg_right (hf.nonneg _)
    rename_i hn
    have hl : L ≤ coord X i := le_of_not_ge fun he => hn ⟨hi.1,he⟩
    rw [ht.inner _ (max_le hl hi.1) hi.2,zero_add]
  exact add_nonneg (by split <;> norm_num) (hf.nonneg _)

theorem flag_lower (hf : Test F) (ht : Covers (max L (left w X B)) A h F)
    (i : ℕ) (t : ℝ) :
    F (coord X i+t) ≤ flag (A+h-t) (B+h+t) X w i := by
  by_cases he : F (coord X i+t) = 0
  · rw [he]
    exact low _ _ _ _ _
  obtain ⟨h₁,h₂⟩ := ht.outer _ he
  have hu := le_max_right L (left w X B)
  rw [flag,ite_eq_left]
  · exact hf.bounded _
  unfold left at *
  constructor <;> linarith

theorem sandwich (ht : ∀ F ∈ T, Test F)
    (hu : ∀ s, L ≤ s → s ≤ A → ∃ F ∈ T, Covers s A h F) (hl : L ≤ A)
    (hw : left w X B ≤ A) (t : ℝ) :
    freq A B X w ≤ freq L B X w + freq (A+h-t) (B+h+t) X w + penalty T X t w := by
  obtain ⟨F,hF,hf⟩ := hu _ (le_max_left _ _) (max_le hl hw)
  have hi : freq A B X w ≤ freq L B X w + smooth F X 0 w := by
    simp only [smooth,freq,add_zero,← sum_add_distrib]
    exact sum_le_sum fun i _ => flag_upper (ht _ hF) hf i
  have hj : smooth F X t w ≤ freq (A+h-t) (B+h+t) X w :=
    sum_le_sum fun i _ => flag_lower (ht _ hF) hf i t
  have hk := single_le_sum (f:=fun G => variation G X t w)
    (fun _ _ => abs_nonneg _) hF
  have he : -(penalty T X t w) ≤ smooth F X t w - smooth F X 0 w :=
    (abs_le.mp hk).1
  linarith

end Dilation

end BeyondBox.Pairs
