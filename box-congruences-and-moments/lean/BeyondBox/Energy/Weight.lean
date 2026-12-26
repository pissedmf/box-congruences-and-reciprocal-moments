module

public import BeyondBox.Energy.Patterns

/-!
# Energy of equal differences of squares, with a restricted divisor weight
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {T R N d e f w v b i j k Z : ℕ}

def weight (R m n : ℕ) := if m = n then small R m else 0

theorem w_nn (R m n : ℕ) : 0 ≤ weight R m n := by
  unfold weight
  split
  · exact small_nn ..
  exact le_rfl

def half (R : ℕ) (u y : ℕ × ℕ) :=
  if val u = val y ∧ y.1 ≤ u.1 then small R (val u) else 0

theorem half_sum (T R : ℕ) :
    ∑ u ∈ boxGrid T, ∑ y ∈ boxGrid T, half R u y ≤ (T:ℝ)^2 * H T * H R ^ 4 := by
  rw [← sum_product']
  unfold half
  rw [← sum_filter]
  refine le_trans ?_ (all_prices T R)
  refine decode_bound decode (fun _ _ => price_nn ..) ?_
  rintro ⟨u,y⟩ h
  obtain ⟨hu,hy⟩ := mem_filter.mp h
  obtain ⟨p,hp,he⟩ := represent (mem_product.mp hu).1 (mem_product.mp hu).2 hy.1 hy.2
  exact ⟨p,hp,he,by simpa only [he] using pay R p⟩

theorem weighted_box (T R : ℕ) :
    ∑ u ∈ boxGrid T, ∑ y ∈ boxGrid T, weight R (val u) (val y) ≤
      2*(T:ℝ)^2*H T*H R^4 := by
  trans ∑ u ∈ boxGrid T, ∑ y ∈ boxGrid T, (half R u y + half R y u)
  · refine sum_le_sum fun u _ => sum_le_sum fun y _ => ?_
    by_cases he : val u = val y
    · simp only [half,weight,he,true_and,↓reduceIte]
      have hn := small_nn R (val y)
      split <;> split <;> linarith
    simp [weight,half,he,Ne.symm he]
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun u y => half R y u)]
  linarith [half_sum T R]

theorem weighted_energy (N R : ℕ) :
    ∑ i ∈ index N, ∑ j ∈ index N, weight R (gap i) (gap j) ≤
      8*(N:ℝ)^2*H (2*N)*H R^4 := by
  have bound (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
      ∑ i ∈ index N, f (gap i) ≤ ∑ u ∈ boxGrid (2*N), f (val u) := by
    rw [boxGrid,sum_product]
    exact factor_bound N f hf
  refine (bound (fun w => ∑ j ∈ index N, weight R w (gap j))
    (fun _ => sum_nonneg fun _ _ => w_nn ..)).trans ?_
  refine (sum_le_sum fun u _ => bound (weight R (val u)) fun _ => w_nn ..).trans ?_
  refine (weighted_box (2*N) R).trans ?_
  push_cast
  exact le_of_eq (by ring)

end Variance

end BeyondBox.Pairs
