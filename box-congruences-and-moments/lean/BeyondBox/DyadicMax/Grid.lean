module

public import BeyondBox.DyadicMax.Maxima

/-!
# Joint maxima over list size and interval length
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance

variable {D : ℕ → ℕ → ℝ → ℝ} {a b : ℕ}

/-- Cauchy--Schwarz on the second axis, retaining the list maximum on each cell. -/
theorem gridMax_le (hp : ∀ n y, D n 0 y = 0) (a b : ℕ) (y : ℝ) :
    gridMax a b D y ≤ (b+1 : ℝ) * ∑ j ∈ range (b+1),
      ∑ l ∈ range (2^(b-j)), sqMax a (cell D j l) y := by
  refine axisMax_le fun p hp' => axisMax_le fun n hn => ?_
  apply (prefix_sq (hp n) hp' y).trans
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum fun l _ => ?_) (by positivity)
  exact le_sqMax (F := cell D j l) hn

/-- A one-axis bound for every cell suffices to control the joint maximum. -/
theorem avg_gridMax_cells (hD : ∀ n p, Good (D n p)) (hp : ∀ n y, D n 0 y = 0)
    (a b : ℕ) :
    avg (gridMax a b D) ≤ (b+1 : ℝ) * ∑ j ∈ range (b+1),
      ∑ l ∈ range (2^(b-j)), avg (sqMax a (cell D j l)) := by
  refine avg_bound_of_nested_sum (good_gridMax hD a b)
    (G := fun j l => sqMax a (cell D j l))
    (fun j l => good_sqMax (fun n => (hD n _).sub (hD n _)) a) _ _ ?_
  exact gridMax_le hp a b

/-- Double dyadic maximal inequality before applying any uniformity in the scales. -/
theorem avg_gridMax (hD : ∀ n p, Good (D n p))
    (hn : ∀ p y, D 0 p y = 0) (hp : ∀ n y, D n 0 y = 0) (a b : ℕ) :
    avg (gridMax a b D) ≤ (b+1 : ℝ) * ∑ j ∈ range (b+1), ∑ l ∈ range (2^(b-j)),
      ((a+1 : ℝ) * ∑ i ∈ range (a+1), ∑ k ∈ range (2^(a-i)),
        avg (fun y => (rect D i k j l y)^2)) := by
  apply (avg_gridMax_cells hD hp a b).trans
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum fun l _ => ?_) (by positivity)
  exact avg_sqMax (F := cell D j l) (fun n => (hD n _).sub (hD n _))
    (by simp [cell, hn]) a

/-- If `C j` bounds each cell's integrated list maximum, sum only over cell levels. -/
theorem avg_gridMax_of_cells (hD : ∀ n p, Good (D n p)) (hp : ∀ n y, D n 0 y = 0)
    {C : ℕ → ℝ}
    (hC : ∀ j ≤ b, ∀ l < 2^(b-j), avg (sqMax a (cell D j l)) ≤ C j) :
    avg (gridMax a b D) ≤ (b+1 : ℝ) * ∑ j ∈ range (b+1), 2^(b-j) * C j := by
  apply (avg_gridMax_cells hD hp a b).trans
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity)
  apply (sum_le_sum (s := range (2^(b-j)))
    (fun l hl => hC j (Nat.le_of_lt_succ (mem_range.mp hj)) l (mem_range.mp hl))).trans_eq
  simp

/-- A uniform list block estimate costs two logarithms on the list side.
There are exactly `2^(b-j)` cells of width `2^j` on the length side. -/
theorem avg_gridMax_le (hD : ∀ n p, Good (D n p)) (hn : ∀ p y, D 0 p y = 0)
    (hp : ∀ n y, D n 0 y = 0) {B : ℕ → ℝ}
    (hB : ∀ i ≤ a, ∀ j ≤ b, ∀ l < 2^(b-j),
      ∑ k ∈ range (2^(a-i)), avg (fun y => (rect D i k j l y)^2) ≤ B j) :
    avg (gridMax a b D) ≤ (a+1 : ℝ)^2 * (b+1 : ℝ) *
      ∑ j ∈ range (b+1), 2^(b-j) * B j := by
  apply (avg_gridMax_of_cells hD hp (C := fun j => (a+1 : ℝ)^2 * B j)
    (a := a) (b := b) ?_).trans_eq
  · rw [mul_assoc, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro j hj l hl
    exact avg_sqMax_le (F := cell D j l) (fun n => (hD n _).sub (hD n _))
      (by simp [cell, hn]) (fun i hi => hB i hi j hj l hl)

/-- A bound for the total at every pair of scales gives a fourth-power logarithmic loss. -/
theorem avg_gridMax_uniform (hD : ∀ n p, Good (D n p)) (hn : ∀ p y, D 0 p y = 0)
    (hp : ∀ n y, D n 0 y = 0) {B : ℕ → ℝ} {C : ℝ}
    (hB : ∀ i ≤ a, ∀ j ≤ b, ∀ l < 2^(b-j),
      ∑ k ∈ range (2^(a-i)), avg (fun y => (rect D i k j l y)^2) ≤ B j)
    (hC : ∀ j ≤ b, 2^(b-j) * B j ≤ C) :
    avg (gridMax a b D) ≤ (a+1 : ℝ)^2 * (b+1 : ℝ)^2 * C := by
  apply (avg_gridMax_le hD hn hp hB).trans
  calc
    _ ≤ (a+1 : ℝ)^2 * (b+1 : ℝ) * ∑ _j ∈ range (b+1), C :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun j hj => hC j (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
    _ = _ := by simp [sq, mul_assoc]

end BeyondBox.DyadicMax
