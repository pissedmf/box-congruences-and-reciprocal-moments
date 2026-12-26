module

public import BeyondBox.Truncation.Trim

/-!
# The expected loss at one frequency and over all positive differences
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {M T R N d e f w v b i j k Z : ℕ} {u p x δ L : ℝ} {a b' : ℤ}

def lost (R w : ℕ) (u p x : ℝ) := hit u p w x - trim R w u p x

def removed (R w : ℕ) := w.divisors.filter (R < ·)

theorem lost_bound (hw : 0 < w) (R : ℕ) (u p x : ℝ) :
    lost R w u p x ≤ ∑ d ∈ removed R w, hit (u/d) (p/d) (w/d) x := by
  have hn (d : ℕ) (_ : d ∈ removed R w) := hit_nn (u/d) (p/d) (w/d) x
  by_cases he : inside x u p w ∧ ¬ kept R w u p x
  · obtain ⟨d,hd,hr,hi⟩ := discarded hw he.1 he.2
    refine le_trans ?_ (single_le_sum hn (mem_filter.mpr ⟨hd,hr⟩))
    simp [lost,hit,trim,he,hi]
  refine le_trans ?_ (sum_nonneg hn)
  unfold lost hit trim
  split <;> split <;> grind

theorem lost_good (R w : ℕ) (u p : ℝ) : Good (lost R w u p) :=
  (good_hit ..).sub (trim_good ..)

theorem lost_avg (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hw : 0 < w) (hR : 0 < R) (u : ℝ) :
    avg (lost R w u p) ≤ (p/R)*divs w := by
  have hg (d : ℕ) (_ : d ∈ removed R w) := good_hit (u/d) (p/d) (w/d)
  refine (avg_mono (lost_good ..) (good_sum hg) (lost_bound hw R u p)).trans ?_
  rw [avg_sum hg]
  trans ∑ _d ∈ removed R w, p/R
  · refine sum_le_sum fun d hd => ?_
    obtain ⟨he,hl⟩ := mem_filter.mp hd
    have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hw
    have hh : p/d ≤ 1 := (div_le_one (by positivity)).mpr
      (h₁.trans (by exact_mod_cast hp))
    rw [avg_hit (by positivity) hh (Nat.div_pos (Nat.le_of_dvd hw
      (Nat.mem_divisors.mp he).1) hp)]
    exact div_le_div_of_nonneg_left h₀ (by positivity) (by exact_mod_cast hl.le)
  rw [sum_const,nsmul_eq_mul,mul_comm,divs]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)

theorem divs_gap (N : ℕ) : ∑ i ∈ index N, divs (gap i) ≤ (2*N*H (2*N))^2 := by
  refine (factor_bound N divs divs_nn).trans ?_
  have hh := pow_le_pow_left₀ (sum_nonneg fun _ _ => divs_nn _) (divs_mean (2*N)) 2
  rw [sq,sum_mul_sum,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => divs_mul i j) hh

end Variance

end BeyondBox.Pairs
