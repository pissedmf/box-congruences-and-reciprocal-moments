module

public import BeyondBox.Avoid.Counterexample

/-!
# The number of available children at a given Hausdorff exponent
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
variable {E : Set ℝ} {s c σ ρ : ℝ}

def exponent (d : ℕ) := ((d:ℝ)+1)/(2*d)

theorem exponent_lt (hd : 2 ≤ d) : exponent d < 1 := by
  have hh : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold exponent
  rw [div_lt_iff₀ (by linarith : 0 < 2*(d:ℝ))]
  linarith

theorem exponent_pos (hd : 2 ≤ d) : 0 < exponent d := by
  have : 0 < d := by omega
  unfold exponent
  positivity

theorem logarithms {s C : ℝ} (hs : 0 < s) :
    ∀ᶠ P : ℝ in atTop, C*(log P)^2 ≤ P^s := by
  have ht := half_pos hs
  filter_upwards [log_square ht,(tendsto_rpow_atTop ht).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℝ)] with P h hl hp
  exact (mul_le_mul hl h (sq_nonneg _) (by positivity)).trans_eq
    (by rw [← rpow_add hp,add_halves])

theorem capacity_bound (hd : 2 ≤ d) (hs : s < exponent d) :
    ∀ᶠ P : ℝ in atTop, 64*((scale d)^2)^s*(log P)^2 ≤
      P^((d:ℝ)+1-d*(2*s)) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [exponent,lt_div_iff₀ (by positivity : 0 < 2*(d:ℝ))] at hs
  exact logarithms (by linarith)

theorem atom {g : Batch d R}
    (h : 64*((scale d)^2)^s*(log g.P)^2 ≤
       (g.P:ℝ)^((d:ℝ)+1-d*(2*s))) :
    1/(g.count:ℝ) ≤ 1/g.next^s := by
  have hr := g.rp
  have hp := g.pos
  have hx := g.positive
  have hm := zero_lt_one.trans_le g.sp
  have hc := scale_pos d
  have hl : R ≤ log g.P := by nlinarith [g.depth,g.base]
  have h₁ : log (8*g.P) ≤ 2*log g.P := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<8) (show 8 ≤ (g.P:ℝ) by linarith [g.pp])]
  have h₂ : 0 < log (8*g.P) := log_pos (by linarith [g.pp])
  have h₃ : R*log (8*g.P) ≤ 2*(log g.P)^2 := by nlinarith
  have ht : g.next^s = (scale d^2)^s * (g.P:ℝ)^((d:ℝ)*(2*s)) := by
    rw [Batch.next,mul_pow,mul_rpow (by positivity) (by positivity),g.eq,
      rpow_natCast_mul hp.le,rpow_mul (by positivity : 0 ≤ (g.P:ℝ)^d)]
    simp
  refine g.mass.trans ?_
  rw [ht,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [rpow_sub hp,le_div_iff₀ (by positivity),rpow_add hp,rpow_natCast,rpow_one,← g.eq] at h
  apply le_of_mul_le_mul_left _ h₂
  calc
    _ = 32*(R*log (8*g.P))*((scale d)^2)^s*(g.P:ℝ)^((d:ℝ)*(2*s)) := by ring
    _ ≤ 32*(2*(log g.P)^2)*((scale d)^2)^s*(g.P:ℝ)^((d:ℝ)*(2*s)) := by gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right g.many hx.le]

end Cantor

end Correlation

end BeyondBox.Pairs
