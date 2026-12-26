module

public import BeyondBox.Avoid.Estimate
public import Mathlib.Analysis.PSeries

/-!
# Choosing consecutive construction stages for a denominator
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

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

open MeasureTheory

variable {E : Set ℝ} {l : Label} {W : ℝ}

theorem crosses {α : Type*} [LinearOrder α] {f : ℕ → α} {x : α}
    (hl : f 0 ≤ x) (hh : ∃ j, x < f j) : ∃ j, f j ≤ x ∧ x < f (j+1) := by
  have hv := Nat.find_spec hh
  generalize he : Nat.find hh = k at hv
  cases k with
  | zero => exact False.elim (hv.not_ge hl)
  | succ j => exact ⟨j,le_of_not_gt (Nat.find_min hh (by omega)),hv⟩

namespace Family

variable (F : Family)

theorem window (h₀ : (F.step 0).P ≤ b^4) (hb : 2 ≤ (b:ℝ))
    (hw : (b:ℝ)^2*W ≤ 1) (hl : 1/(b:ℝ)^4 ≤ W) :
    volume.real (F.approximations b W) ≤
      2000000*scale F.d^4*√(log b)*b*W := by
  obtain ⟨j,hu,hv⟩ := crosses (f:=fun i => (F.step i).P) h₀
    (F.prime_large.eventually (eventually_gt_atTop (b^4))).exists
  have hp : 0 < (b:ℝ) := by linarith
  have ht : (b:ℝ)^4 ≤ (F.step (j+1)).X :=
    le_trans (by exact_mod_cast hv.le) (F.step _).xp
  have hi : 1/(F.step (j+1)).X ≤ W :=
    (one_div_le_one_div_of_le (by positivity) ht).trans hl
  have hs := (F.step j).depth
  have hr : (F.level j).R ≤ 2*√(log b) := by
    have hg := log_le_log (F.step j).pos (show ((F.step j).P:ℝ) ≤ b^4 by exact_mod_cast hu)
    rw [log_pow] at hg
    norm_num at hg
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,sq_sqrt (log_nonneg (by linarith : (1:ℝ) ≤ b))]
    linarith
  have h₁ : 0 < W := lt_of_lt_of_le (by positivity) hl
  exact (F.estimate hb hw hi).trans (by
    linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1000000*scale F.d^4*b*W)])

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
