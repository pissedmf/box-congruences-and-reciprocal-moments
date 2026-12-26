module

public import BeyondBox.Targets.Long

/-!
# Uniform asymptotic for consecutive targets in a rectangular product box
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

open PrimeBins

/-- A consecutive block of arbitrary starting point. The error is relative to
`k*m*n/q`, uniformly in all the parameters following the eventual quantifier. -/
theorem consecutive (mt : Mertens) (avg : Tail.Mean) (s : Shiu)
    (hδ : 0 < δ) (hη : 0 < η) (hρ : 0 < ρ) (hu : ρ < 1/2)
    (hA : 0 < A) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m q k : ℕ, ∀ a z : ℤ, 0 < q → IsCoprime a (q:ℤ) →
      A*n ≤ (m:ℝ) → (m:ℝ) ≤ C*n → (q:ℝ) ≤ (n:ℝ)^(2-δ) →
      (n:ℝ)^η ≤ k → (q:ℝ) ≤ k*n*(log n)^(1/2-ρ) →
      |(q:ℝ)*block a z q m n k / ((k:ℝ)*m*n) - 1| < ε := by
  let t := min δ (min (1/8) (η/8))
  have ht : 0 < t := by unfold t; positivity
  have h₁ : t ≤ δ := min_le_left _ _
  have h₂ : t ≤ 1/8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₃ : t ≤ η/8 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hs : t ≤ 1/2 := by linarith
  have hz := mul_pos he hA
  filter_upwards [short hC ht hs (by linarith : 8*t ≤ η) hz,
    long mt avg s ht hs hρ hu hA C hz,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with n hl hr hx m q k a z hq ha hm hM htop hk hthin
  have hn := zero_lt_one.trans (show 1 < (n:ℝ) from hx)
  have hp : 0 < (m:ℝ) := (mul_pos hA hn).trans_le hm
  have hK : 0 < (k:ℝ) := (rpow_pos_of_pos hn η).trans_le hk
  let r : ℚ := ⟨a,q,hq.ne',by simpa using Int.isCoprime_iff_nat_coprime.mp ha⟩
  have err : |(q:ℝ)*block a z q m n k - (k:ℝ)*m*n| < ε*A*k*(n:ℝ)^2 := by
    rcases le_total (q:ℝ) (n*exp (t*log n)) with h|h
    · rw [rpow_def_of_pos hn,mul_comm] at hk
      exact hl r h m k hM hk z
    have hu' : (q:ℝ)*exp (t*log n) ≤ (n:ℝ)^2 := by
      rw [rpow_def_of_pos hn] at htop
      refine (mul_le_mul_of_nonneg_right htop (exp_pos _).le).trans ?_
      rw [← exp_add]
      have he' : (n:ℝ)^2 = exp (log n + log n) := by rw [exp_add,exp_log hn,sq]
      rw [he',exp_le_exp]
      nlinarith [log_pos hx]
    rw [rpow_def_of_pos (log_pos hx),mul_comm (log (log n))] at hthin
    exact hr r ⟨h,hu'⟩ m k hm hM hthin z
  rw [div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : 0 < (k:ℝ)*m*n),
    div_lt_iff₀ (by positivity)]
  exact err.trans_le (by linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ε*k*n)])

end Targets

end BeyondBox.Pairs
