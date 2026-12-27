module

public import BeyondBox.BilliardLaw.Windows
public import BeyondBox.BilliardLaw.Gauge
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import BeyondBox.DoublePell.Spectrum

/-!
# Balanced products as differences of positive squares
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open BeyondBox.DoublePell

private theorem product_squares {x : ℝ} {d u v : ℕ} (hx : 0 < x)
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (h : v ≤ u)
    (hu' : (u : ℝ) ≤ 11 / 10 * x) (hv' : (v : ℝ) ≤ 11 / 10 * x) :
    ∃ r s : ℕ, 0 < s ∧ s < r ∧ (r : ℝ) ≤ 4 * d * x ∧
      (r : ℝ) ^ 2 - (s : ℝ) ^ 2 = 8 * d * ((u : ℝ) * v) := by
  have hdu : u ≤ d * u := Nat.le_mul_of_pos_left _ hd
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
  refine ⟨2 * (d * u) + v, 2 * (d * u) - v, by omega, by omega, ?_, ?_⟩
  · push_cast
    linarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right hd' hx.le]
  · rw [Nat.cast_sub (by omega : v ≤ 2 * (d * u))]
    push_cast
    ring

theorem Balanced.squares {i n d : ℕ} (hn : Balanced i n) (hd : 0 < d) :
    ∃ r s : ℕ, 0 < s ∧ s < r ∧ (r : ℝ) ≤ 4 * d * √(X i) ∧
      (r : ℝ) ^ 2 - (s : ℝ) ^ 2 = 8 * d * n := by
  obtain ⟨u,v,rfl,hu,hu',hv,hv'⟩ := hn
  have hx := sqrt_pos_of_pos (X_pos i)
  have hu₀ : 0 < u := by exact_mod_cast hx.trans_le hu
  have hv₀ : 0 < v := by exact_mod_cast hx.trans_le hv
  rw [Nat.cast_mul]
  rcases le_total v u with h|h
  · exact product_squares hx hd hu₀ hv₀ h hu' hv'
  · rw [mul_comm (u : ℝ)]
    exact product_squares hx hd hv₀ hu₀ h hv' hu'

def scaledGap (ψ : ℕ → ℝ) (α : ℝ) (N : ℕ) : ℝ := N * δ α N / ψ N

def smallGapIO (ψ : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ᶠ N : ℕ in atTop, δ α N ≤ ψ N / N

theorem scaledGap_le {ψ : ℕ → ℝ} (hψ : Gauge ψ) {α : ℝ} {N : ℕ} (hN : 0 < N)
    {v : ℝ} : scaledGap ψ α N ≤ v ↔ δ α N ≤ v * ψ N / N := by
  rw [scaledGap, div_le_iff₀ (hψ.pos N hN), le_div_iff₀ (by positivity), mul_comm (N : ℝ)]

theorem scaledGap_nonneg {ψ : ℕ → ℝ} (hψ : Gauge ψ) {α : ℝ} {N : ℕ} (hN : 0 < N) :
    0 ≤ scaledGap ψ α N := div_nonneg
  (mul_nonneg (Nat.cast_nonneg _) (δ_nonneg α N)) (hψ.pos _ hN).le

theorem ae_irrational : ∀ᵐ α : ℝ, Irrational α := by
  rw [ae_iff]
  have he : {α : ℝ | ¬Irrational α} = Set.range ((↑) : ℚ → ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Irrational, not_not]
  rw [he]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume

end BeyondBox.BilliardLaw
