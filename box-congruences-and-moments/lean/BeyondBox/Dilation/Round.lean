module

public import BeyondBox.Dilation.Compare

/-!
# Rounding the sides of rectangles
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

theorem rounding (hx : 0 < X) (hc : 0 < c) (A B : ℝ) :
    |(⌊exp A*X⌋₊:ℝ) * (⌊exp B*X⌋₊ * (c/X)) - c*exp (A+B)*X| ≤
      (exp A + exp B)*c := by
  let m : ℝ := ⌊exp A*X⌋₊
  let n : ℝ := ⌊exp B*X⌋₊
  have hm : m ≤ exp A*X := Nat.floor_le (by positivity)
  have hn : n ≤ exp B*X := Nat.floor_le (by positivity)
  have hp : 0 ≤ m := Nat.cast_nonneg _
  have hq : 0 ≤ n := Nat.cast_nonneg _
  have ha : exp A*X < m+1 := Nat.lt_floor_add_one _
  have hb : exp B*X < n+1 := Nat.lt_floor_add_one _
  have he : |m*n-exp A*X*(exp B*X)| ≤ (exp A+exp B)*X := by
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ha.le hq,
        mul_le_mul_of_nonneg_left hb.le (show 0 ≤ exp A*X by positivity)]
    · nlinarith [mul_le_mul hm hn hq (by positivity),exp_pos A,exp_pos B]
  have hi := mul_le_mul_of_nonneg_right he (show 0 ≤ c/X by positivity)
  rw [← abs_of_nonneg (show 0 ≤ c/X by positivity),← abs_mul,
    abs_of_nonneg (show 0 ≤ c/X by positivity),mul_assoc (exp A+exp B),
    mul_div_cancel₀ _ hx.ne'] at hi
  rw [exp_add]
  convert hi using 2
  dsimp [m,n]
  field_simp

theorem rounded (m : Tail.Rows C X δ K r) (hx : 0 < X) (hc : 0 < c) (hu : c ≤ C)
    (hk : 0 ≤ k) (hb : Tail.Box C X k (exp A*X) (exp B*X)) (u : ℝ) :
    |mass r u c X A B - c*exp (A+B)| ≤
      8*exp (k+A) + K*exp (-(δ/16)*k) + (exp A+exp B)*c/X := by
  have hd : exp A*X*(exp B*X) ≤ exp (A+B)*X^2 := le_of_eq (by rw [exp_add]; ring)
  have hn := Nat.floor_le (show 0 ≤ exp A*X by positivity)
  have hs (i) (hi : i ∈ segmentN ⌊exp A*X⌋₊) :=
    And.intro (show 0 < i from (mem_Icc.mp hi).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hn)
  have he := rectangle m hb hk hc hu hd hs (Nat.floor_le (by positivity)) u
  rw [segment_card,← Size.box,← tile_eq hx] at he
  have hh := (abs_sub_le _ _ _).trans (add_le_add he (rounding hx hc A B))
  have hi := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*exp k by positivity)
  unfold mass
  rw [div_sub' hx.ne',mul_comm X (c * exp (A+B)),abs_div,abs_of_pos hx,div_le_iff₀ hx,
    add_mul ((8:ℝ)*_+_),div_mul_cancel₀ _ hx.ne',exp_add k]
  linarith only [hh,hi]

end Dilation

end BeyondBox.Pairs
