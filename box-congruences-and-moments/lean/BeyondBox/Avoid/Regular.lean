module

public import BeyondBox.Avoid.Summable

/-!
# Simultaneous approximation and square-divisor restrictions for every denominator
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

/-- Both restrictions apply to unreduced fractions too. -/
def Regular (α : ℝ) := ∀ᶠ b : ℕ in atTop, ∀ a : ℤ,
  1/((b:ℝ)^2*(log b)^2) < |α-a/b| ∧
  (|α-a/b| ≤ 1/(b:ℝ)^2 → ∀ s : ℕ, s^2 ∣ b → (s:ℝ) ≤ (log b)^2)

theorem dyad_index : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.2
  exact fun n => (eventually_ge_atTop (2^n)).mono fun _ h =>
    Nat.le_log_of_pow_le (by decide) h

theorem Family.regular (F : Family) :
    ∀ᵐ x ∂volume, x ∈ unit → Regular (F.value x) := by
  filter_upwards [F.typical] with x hx
  intro hx'
  filter_upwards [dyad_index.eventually hx,dyad_index.eventually (eventually_ge_atTop 4),
    eventually_gt_atTop (0:ℕ)] with b hv hn hb
  let n := Nat.log 2 b
  have hh : b ∈ dyad n := mem_Ico.mpr
    ⟨Nat.pow_log_le_self 2 hb.ne',Nat.lt_pow_succ_log_self (by decide) b⟩
  have h₁ := (band_logs hn hh).2.2.1
  have hp : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < (n:ℝ) := by linarith
  have hr : 0 < log b := by linarith
  have ht : (n:ℝ)^2 ≤ 4*(log b)^2 := by nlinarith
  intro a
  constructor
  · by_contra! he
    refine hv.1 ⟨hx',b,hh,a,he.trans ?_⟩
    change 1/((b:ℝ)^2*(log b)^2) ≤ 4/(n:ℝ)^2/b^2
    field_simp
    linarith
  intro he s hs
  by_contra! hu
  have hl : n^2 < 4*s := by exact_mod_cast (show (n:ℝ)^2 < 4*s by linarith)
  exact hv.2 ⟨hx',b,mem_filter.mpr ⟨hh,s,hl,hs⟩,a,he⟩

theorem log_square {t : ℝ} (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, (log X)^2 ≤ X^t := by
  filter_upwards [tendsto_log_atTop.eventually
    (Thin.absorb (c:=1) (half_pos ht) zero_lt_one),eventually_gt_atTop (1:ℝ)] with X h hx
  simp only [one_mul] at h
  refine (pow_le_pow_left₀ (log_pos hx).le h 2).trans_eq ?_
  rw [sq,← exp_add,rpow_def_of_pos (zero_lt_one.trans hx)]
  congr 1
  ring

end Cantor

end Correlation

end BeyondBox.Pairs
