module

public import BeyondBox.DyadicMax.Profile

/-!
# Joint exceptional-set bound at a fixed list scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance MeasureTheory

variable {r q X p L c E t β A : ℝ}

/-- The normalized profile is largest at the smallest band endpoint
and the largest number of grid cells. -/
theorem relative_mono {p₀ L₀ : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ p) (hL : 0 ≤ L)
    (hL₀ : L ≤ L₀) (hq : q ≤ 1) (hX : 0 < X) (r : ℝ) :
    relative r q X p L ≤ relative r q X p₀ L₀ := by
  unfold relative
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp₀ hp (by norm_num)) (by positivity))
    (mul_le_mul
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hp₀ hp (by linarith)) (by positivity))
      (Real.rpow_le_rpow hL hL₀ (by linarith)) (by positivity) (by positivity))

/-- Two powers after Chebyshev at threshold `X^(-β)`. The band endpoint
is at least `c * X^(-t)` and the number of cells is at most `E * X^β`. -/
def tail (r q t β c E X : ℝ) : ℝ :=
  c^(-1 : ℝ) * X^(2*β-2+t) + c^(q-2) * E^(1-q) * X^(β*(3-q)-r+t*(2-q))

theorem relative_at_edge (hX : 0 < X) (hc : 0 < c) (hE : 0 < E) (r q t β : ℝ) :
    relative r q X (c * X^(-t)) (E * X^β) / (X^(-β))^2 = tail r q t β c E X := by
  have hpow : (X^(-β))^2 = X^(-β*2) := by
    rw [Real.rpow_mul hX.le, Real.rpow_two]
  unfold relative tail
  rw [hpow, Real.mul_rpow hc.le (by positivity), Real.mul_rpow hc.le (by positivity),
    Real.mul_rpow hE.le (by positivity), ← Real.rpow_mul hX.le, ← Real.rpow_mul hX.le,
    ← Real.rpow_mul hX.le, add_div]
  congr 1
  · rw [show 2*β-2+t = -2 + (-t)*(-1) - (-β*2) by ring, Real.rpow_sub hX,
      Real.rpow_add hX]
    ring
  · rw [show β*(3-q)-r+t*(2-q) = -r + (-t)*(q-2) + β*(1-q) - (-β*2) by ring,
      Real.rpow_sub hX, Real.rpow_add hX, Real.rpow_add hX]
    ring

/-- Uniform joint failure bound for any finite family of length bands and directions. -/
theorem joint_power_tail {ι : Type*} (s : Finset ι)
    (D : ι → ℕ → ℕ → ℝ → ℝ) (p : ι → ℝ) (a b : ℕ)
    (hX : 0 < X) (hc : 0 < c) (hE : 0 < E) (hq : q ≤ 1) (hA : 0 ≤ A)
    (hp : ∀ z ∈ s, c * X^(-t) ≤ p z) (hb : (2:ℝ)^b ≤ E * X^β)
    (hD : ∀ z ∈ s, ∀ n w, Good (D z n w))
    (hn : ∀ z ∈ s, ∀ w y, D z 0 w y = 0)
    (hw : ∀ z ∈ s, ∀ n y, D z n 0 y = 0)
    (hB : ∀ z ∈ s, ∀ i ≤ a, ∀ j ≤ b, ∀ l < 2^(b-j),
      ∑ k ∈ range (2^(a-i)), avg (fun y => (rect (D z) i k j l y)^2) ≤
        A * profile r q X (p z / 2^(b-j))) :
    law.real {y | ∃ z ∈ s, ∃ n ≤ 2^a, ∃ w ≤ 2^b,
      X^(-β) * (X^2 * p z) < |D z n w y|} ≤
        s.card * ((a+1 : ℝ)^2 * (b+1 : ℝ)^2 * A) * tail r q t β c E X := by
  have hpos : 0 < c * X^(-t) := by positivity
  have hband (z) (hz : z ∈ s) : 0 < p z := hpos.trans_le (hp z hz)
  let K := (a+1 : ℝ)^2 * (b+1 : ℝ)^2 * A
  let C := K * relative r q X (c * X^(-t)) (E * X^β)
  have hC (z) (hz : z ∈ s) : avg (gridMax a b (D z)) / (X^2 * p z)^2 ≤ C := by
    apply (avg_gridMax_relative (hD z hz) (hn z hz) (hw z hz) hX (hband z hz)
      hq hA (hB z hz)).trans
    exact mul_le_mul_of_nonneg_left
      (relative_mono hpos (hp z hz) (by positivity) hb hq hX r) (by positivity)
  apply (joint_tail s D a b (fun z => X^2 * p z) (fun _ => C) (u := X^(-β))
    hD (by positivity) (fun z hz => mul_pos (by positivity) (hband z hz)) hC).trans_eq
  rw [sum_const, nsmul_eq_mul, ← relative_at_edge hX hc hE]
  unfold C K
  ring

end BeyondBox.DyadicMax
