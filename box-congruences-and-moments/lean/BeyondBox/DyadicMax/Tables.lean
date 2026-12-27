module

public import BeyondBox.DyadicMax.Bands
public import BeyondBox.DyadicMax.Tail

/-!
# Testing one-sided counts on length grids
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance

variable {ι : Type*}

/-- One-sided counts indexed by direction, list size, arc length and center.
The model is needed only for lengths at most `1/2` except for measurability and
the empty-list convention. -/
structure Counter (ι : Type*) where
  mass : ℕ → ℝ
  count : ι → ℕ → ℝ → ℝ → ℝ
  nonneg : ∀ n, 0 ≤ mass n
  mass_zero : mass 0 = 0
  empty : ∀ z x y, count z 0 x y = 0
  at_zero : ∀ z n y, count z n 0 y = 0
  good : ∀ z n x, Good (count z n x)
  mono : ∀ z n y, MonotoneOn (fun x => count z n x y) (Set.Icc 0 (1/2))

theorem point_mul (P : ℝ) {b j : ℕ} (hj : j ≤ b) (l : ℕ) :
    point P (2^b) (l*2^j) = point P (2^(b-j)) l := by
  unfold point
  push_cast
  have h := pow_sub_mul_pow (2:ℝ) hj
  rw [← h]
  field_simp

namespace Counter

variable (C : Counter ι)

/-- Discrepancy for the half-open arc between offsets `u` and `u+v`. -/
def slice (z : ι) (u v : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  C.count z n (u+v) y - C.count z n u y - C.mass n * v

/-- Grid discrepancy on one band and direction. -/
def table (z : ι) (P : ℝ) (b n w : ℕ) (y : ℝ) : ℝ :=
  C.count z n (point P (2^b) w) y - C.mass n * point P (2^b) w

theorem table_good (z : ι) (P : ℝ) (b n w : ℕ) : Good (C.table z P b n w) :=
  (C.good z n _).sub (good_const _)

theorem table_empty (z : ι) (P : ℝ) (b w : ℕ) (y : ℝ) :
    C.table z P b 0 w y = 0 := by simp [table, C.empty, C.mass_zero]

theorem table_at_zero (z : ι) (P : ℝ) (b n : ℕ) (y : ℝ) :
    C.table z P b n 0 y = 0 := by simp [table, point, C.at_zero]

theorem cell_eq_slice (z : ι) (P : ℝ) {b j : ℕ} (hj : j ≤ b) (l : ℕ) :
    cell (C.table z P b) j l = C.slice z (point P (2^(b-j)) l) (P / 2^(b-j)) := by
  funext n y
  unfold cell table slice
  rw [point_mul P hj (l+1), point_mul P hj l, point_succ]
  push_cast
  ring

/-- Exactly the fixed-size input for a single dyadic list scale. -/
def BlockBound (z : ι) (m : ℕ) (r q A : ℝ) : Prop :=
  ∀ i ≤ m+1, ∀ u v : ℝ, 0 ≤ u → 1 / (scale m)^2 ≤ v → u+v ≤ 1/2 →
    ∑ k ∈ range (2^(m+1-i)), avg (fun y => (inc (C.slice z u v) i k y)^2) ≤
      A * profile r q (scale m) v

theorem table_blocks {z : ι} {m b : ℕ} {P r q A : ℝ}
    (hB : C.BlockBound z m r q A)
    (hP : 0 < P) (hhalf : P ≤ 1/2) (hfinest : 1 / (scale m)^2 ≤ P / 2^b)
    (i : ℕ) (hi : i ≤ m+1) (j : ℕ) (hj : j ≤ b) (l : ℕ) (hl : l < 2^(b-j)) :
    ∑ k ∈ range (2^(m+1-i)), avg (fun y => (rect (C.table z P b) i k j l y)^2) ≤
      A * profile r q (scale m) (P / 2^(b-j)) := by
  simp only [rect, C.cell_eq_slice z P hj]
  apply hB i hi
  · unfold point
    positivity
  · exact hfinest.trans (div_le_div_of_nonneg_left hP.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le b j)))
  · have he := (point_le hP (by positivity : 0 < (2:ℕ)^(b-j)) hl).trans hhalf
    rw [point_succ] at he
    push_cast at he
    exact he

/-- Extend all grid tests on a band to the continuum of lengths in that band. -/
theorem from_table {z : ι} {m n : ℕ} {P x β y : ℝ}
    (hP : 0 < P) (hhalf : P ≤ 1/2) (hx : P ≤ 2*x) (hxp : x ≤ P)
    (h : ∀ w ≤ 2^depth β m, |C.table z P (depth β m) n w y| ≤
      (scale m)^(-β) * ((scale m)^2 * P)) :
    |C.count z n x y - C.mass n * x| ≤
      2 * (scale m)^(-β) * ((scale m)^2 + C.mass n) * x := by
  have hm : MonotoneOn (fun x => C.count z n x y) (Set.Icc 0 P) :=
    (C.mono z n y).mono (Set.Icc_subset_Icc_right hhalf)
  exact interpolate_band (scale_pos m) hP (by positivity) (C.nonneg n) hm hx hxp
    (Real.rpow_pos_of_pos (scale_pos m) _) (mesh_le β m) h

end Counter

end BeyondBox.DyadicMax
