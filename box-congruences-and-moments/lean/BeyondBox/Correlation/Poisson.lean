module

public import BeyondBox.Correlation.Test

/-!
# Integral on the ordered cone with first point pinned at zero
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open MeasureTheory

def pin (v : Fin k → ℝ) : Fin (k+1) → ℝ := Fin.cons 0 v

@[simp] theorem first (v : Fin k → ℝ) : pin v 0 = 0 := by simp [pin]

@[simp] theorem later (v : Fin k → ℝ) (i : Fin k) : pin v i.succ = v i := by simp [pin]

def sector (k : ℕ) := {x : Fin k → ℝ | Monotone (pin x)}

def poisson (k : ℕ) : ℝ :=
  (∫⁻ v : Fin k → ℝ, (sector k).indicator
    (fun x => ENNReal.ofReal (test (k+1) (pin x))) v).toReal

theorem comparison (k : ℕ) : poisson k ≤ (2*radius)^k := by
  let cube := Set.Icc (0 : Fin k → ℝ) (fun _ => 2*radius)
  have hc : MeasurableSet cube := measurableSet_Icc
  have hr : 0 < 2*radius := by unfold radius; norm_num
  have hv : volume cube = ENNReal.ofReal ((2*radius)^k) := by
    simp [cube,Real.volume_Icc_pi,ENNReal.ofReal_pow hr.le]
  have h : (sector k).indicator (fun x => ENNReal.ofReal (test (k+1) (pin x))) ≤
      cube.indicator (1 : (Fin k → ℝ) → ℝ≥0∞) := by
    intro x
    by_cases hx : x ∈ sector k
    · rw [Set.indicator_of_mem hx]
      by_cases ht : test (k+1) (pin x) = 0
      · simp [ht]
      have h₁ (i : Fin k) : 0 ≤ x i := by
        simpa using (show Monotone (pin x) from hx) (Fin.zero_le i.succ)
      have h₂ (i : Fin k) : x i ≤ 2*radius := by
        have hp := support ht i.succ 0
        simpa [abs_of_nonneg (h₁ i)] using hp.le
      rw [Set.indicator_of_mem (show x ∈ cube from ⟨h₁,h₂⟩)]
      simpa using ENNReal.ofReal_le_ofReal (bounded (pin x))
    rw [Set.indicator_of_notMem hx]
    exact bot_le
  have ht := lintegral_mono (μ := volume) h
  rw [lintegral_indicator_one hc,hv] at ht
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Correlation

end BeyondBox.Pairs
