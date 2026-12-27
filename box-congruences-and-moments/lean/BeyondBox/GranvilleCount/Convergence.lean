module

public import BeyondBox.GranvilleCount.Inversion
public import Mathlib.Analysis.PSeries

/-!
# Absolute convergence with a power moment
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius

/-- The two-index version also handles a test at 2 depending on the trial square part.
The ordinary case is `ρ m k = ρ₀ (m*k)`. -/
structure Density (ρ : ℕ → ℕ → ℝ) : Prop where
  zero : ∀ m k, m * k = 0 → ρ m k = 0
  nonneg : ∀ m k, 0 ≤ ρ m k
  decay : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ m k : ℕ, 0 < m*k →
    ρ m k ≤ C * ((m*k:ℕ) : ℝ) ^ (-2 + ε)

/-- Signed density after differencing in the square-divisor variable. -/
def sigma (ρ : ℕ → ℕ → ℝ) (m : ℕ) := ∑' k, (μ k : ℝ) * ρ m k

def series (w : ℝ) (ρ : ℕ → ℕ → ℝ) := ∑' m : ℕ, (m : ℝ)^w * sigma ρ m

def term (w : ℝ) (ρ : ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  (μ p.2 : ℝ) * ((p.1 : ℝ)^w * ρ p.1 p.2)

def moment (w a : ℝ) (ρ : ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  |term w ρ p| * ((p.1*p.2:ℕ) : ℝ)^a

variable {ρ : ℕ → ℕ → ℝ} {w a : ℝ}

theorem Density.zero_term (hρ : Density ρ) {p : ℕ × ℕ} (h : p.1*p.2 = 0) :
    term w ρ p = 0 := by simp [term, hρ.zero _ _ h]

theorem Density.summable_moment (hρ : Density ρ) (hw : 0 ≤ w) (ha : w + a < 1) :
    Summable (moment w a ρ) := by
  let ε := (1 - (w+a))/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨C, hC, h⟩ := hρ.decay ε he
  let z := w + (-2 + ε) + a
  have hz : z < -1 := by unfold z ε; linarith
  have hs : Summable (fun n : ℕ ↦ (n : ℝ)^z) := Real.summable_nat_rpow.mpr hz
  have hprod : Summable (fun p : ℕ × ℕ ↦ (p.1:ℝ)^z * (p.2:ℝ)^z) :=
    hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun p ↦ by unfold moment; positivity) (fun p ↦ ?_)
    (hprod.mul_left C)
  change _ ≤ C * ((p.1 : ℝ)^z * (p.2 : ℝ)^z)
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (p.1*p.2) with h0 | h0
  · rw [moment, hρ.zero_term h0, abs_zero, zero_mul]
    positivity
  have ht : 0 < ((p.1*p.2:ℕ) : ℝ) := by exact_mod_cast h0
  have hm := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) p.1)
    (Nat.cast_le.mpr (Nat.le_of_dvd h0 (dvd_mul_right _ _))) hw
  unfold moment term
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (hρ.nonneg _ _))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (abs_mu _) (mul_le_mul hm (h _ _ h0)
    (hρ.nonneg _ _) (by positivity)) (mul_nonneg (by positivity) (hρ.nonneg _ _))
    zero_le_one) (by positivity)).trans_eq ?_
  rw [show z = w + (-2 + ε) + a from rfl, Real.rpow_add ht (w + (-2 + ε)) a,
    Real.rpow_add ht w (-2 + ε)]
  ring

theorem Density.summable_term (hρ : Density ρ) (hw : 0 ≤ w) (hw' : w < 1) :
    Summable (term w ρ) := by
  have h := hρ.summable_moment hw (show w + 0 < 1 by simpa)
  change Summable (fun p ↦ |term w ρ p| * ((p.1*p.2:ℕ) : ℝ)^(0:ℝ)) at h
  simp only [Real.rpow_zero, mul_one] at h
  exact h.of_abs

theorem Density.summable_sigma (hρ : Density ρ) (m : ℕ) :
    Summable (fun k ↦ (μ k : ℝ) * ρ m k) := by
  have ht := (hρ.summable_term le_rfl zero_lt_one).comp_injective
    (show Function.Injective (fun k : ℕ ↦ (m,k)) from fun _ _ h ↦ (Prod.mk.inj h).2)
  change Summable (fun k ↦ term 0 ρ (m,k)) at ht
  simpa only [term, Real.rpow_zero, one_mul] using ht

theorem Density.series_eq (hρ : Density ρ) (hw : 0 ≤ w) (hw' : w < 1) :
    series w ρ = ∑' p, term w ρ p := by
  rw [(hρ.summable_term hw hw').tsum_prod]
  apply tsum_congr
  intro m
  rw [sigma, ← (hρ.summable_sigma m).tsum_mul_left]
  exact tsum_congr (fun k ↦ by unfold term; ring)

end BeyondBox.GranvilleCount
