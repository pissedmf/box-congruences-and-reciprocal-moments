module

public import BeyondBox.Dilation.Rectangle

/-!
# A sparse coordinate set costs little among the selected products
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

theorem square (h : 0 ≤ C) (hx : 0 < X) (hk : 0 ≤ k) :
    Tail.Box C X k (C*X) (C*X) := by
  refine ⟨by positivity,by positivity,by exact le_of_eq (by ring),?_⟩
  rw [← two_mul,← mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

theorem marginal (m : Tail.Rows C X δ K r) (u : ℝ)
    (hk : 0 ≤ k) (hx : 0 < X) (hc : 0 < c) (hu : c ≤ C)
    (hs : S ⊆ segmentN ⌊C*X⌋₊) :
    ((region (sample r u c X (C^2)) S (segmentN ⌊C*X⌋₊)).card:ℝ) ≤
      (8*exp k+C*c)*S.card + K*X*exp (-(δ/16)*k) := by
  have hC := hc.trans_le hu
  have hn := Nat.floor_le (show 0 ≤ C*X by positivity)
  have he := rectangle m (square hC.le hx hk) hk hc hu
    (show C*X*(C*X) ≤ C^2*X^2 by exact le_of_eq (by ring))
    (fun i hi => And.intro (show 0 < i from (mem_Icc.mp (hs hi)).1)
      ((Nat.cast_le.mpr (mem_Icc.mp (hs hi)).2).trans hn)) hn u
  have ha : (⌊C*X⌋₊:ℝ)*(c/X) ≤ C*c :=
    (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by field_simp)
  linarith [(abs_le.mp he).2,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg S.card)]

theorem few (m : Mertens) (hc : 2 ≤ C) :
    ∀ᶠ X : ℝ in atTop,
      ((fewBad ⌊C*X⌋₊ (clock X)).card:ℝ) ≤ (100000000000000000*C/clock X)*X := by
  filter_upwards [eventually_clock.eventually (Ready.setup m),
    eventually_clock.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop C] with X he hq hx
  have hp : 1 < X := by linarith
  have hx' := zero_lt_one.trans hp
  have hC : 0 < C := by linarith
  have hn := Nat.floor_le (show 0 ≤ C*X by positivity)
  have h : Ready ⌊C*X⌋₊ (clock X) := by
    apply he
    · rw [recover hp]
      nlinarith [Nat.lt_floor_add_one (C*X)]
    · rw [two_mul,exp_add,← N,recover hp]
      exact hn.trans_lt (mul_lt_mul_of_pos_right hx hx')
  rw [div_mul_eq_mul_div,le_div_iff₀ hq,mul_assoc]
  exact (h.discard m).trans (mul_le_mul_of_nonneg_left hn (by norm_num))

theorem decay (hd : 0 < δ) :
    Tendsto (fun k : ℝ => exp (-(δ/16)*k)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(δ/16) < 0))

theorem damp (hd : 0 < δ) (K : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 ≤ k ∧ K * exp (-(δ/16)*k) < ε := by
  have hh := (decay hd).const_mul K
  rw [mul_zero] at hh
  exact ((eventually_ge_atTop (0:ℝ)).and (hh.eventually (gt_mem_nhds hε))).exists

end Dilation

end BeyondBox.Pairs
