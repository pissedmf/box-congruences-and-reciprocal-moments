module

public import BeyondBox.Dimension.Levels

/-!
# Local mass from the spacing of the children at the finer scale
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

namespace Family

variable (F : Family)

theorem distinct_count (he : E ⊆ unit) (ht : 0 < t)
    (h : ∀ y ∈ E, |F.value y-x| ≤ t) (j : ℕ) :
    ((F.used j E).card:ℝ) ≤ 4*t/(F.step j).gap+3 := by
  let T := F.used j E
  let g := F.step j
  have hs (i : ℕ) (hi : i ∈ T) : ∃ y ∈ E, (F.level (j+1)).slot y = i :=
    (mem_filter.mp hi).2
  choose! y hy hz using hs
  have hp := g.gp
  let f := fun i => 2*(F.value (y i)-x)/g.gap
  rw [show 4*t/(F.step j).gap=2*(2*t/g.gap) by unfold g; ring]
  apply Primitive.separated f (by positivity)
  · intro i hi
    unfold f
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h (y i) (hy i hi)) (by norm_num)) hp.le
  intro i hi k hk hik
  have hl (v) (hv : v ∈ T) : F.value (y v) ∈ (F.level (j+1)).cell v := by
    simpa only [hz v hv] using F.inside (he (hy v hv)) (j+1)
  have ha := g.apart (F.info hi) (F.info hk)
    (fun heq => hik (F.tags j E hi hk heq)) (hl i hi) (hl k hk)
  unfold f
  rw [← sub_div,← mul_sub,sub_sub_sub_cancel_right,abs_div,abs_mul,
    abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2),le_div_iff₀ hp]
  linarith

theorem separated_mass (he : E ⊆ unit) (ht : 0 < t)
    (h : ∀ y ∈ E, |F.value y-x| ≤ t) (j : ℕ) :
    volume.real E ≤ 12800*(scale F.d)^2*(F.level j).R^2*t+3/((F.level (j+1)).size:ℝ) := by
  let g := F.step j
  have hp := g.gp
  have hn := g.count_pos
  have hr := g.rp
  have hx := g.positive
  have hc := scale_pos F.d
  have hm := zero_lt_one.trans_le g.sp
  have hv : (g.count:ℝ) ≤ (F.level (j+1)).size := Nat.cast_le.mpr
    (Nat.le_mul_of_pos_left _ (F.level j).hp)
  refine ((F.level (j+1)).bound he).trans
    ((div_le_div_of_nonneg_right (F.distinct_count he ht h j) (Nat.cast_nonneg _)).trans ?_)
  rw [add_div]
  refine add_le_add_left ?_ _
  rw [div_eq_mul_one_div]
  have hl := (one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) hv).trans g.mass
  refine (mul_le_mul_of_nonneg_left hl (by change 0 ≤ 4*t/g.gap; positivity)).trans_eq ?_
  change 4*t/g.gap*(32*(F.level j).R/(g.S.card*g.X)) = _
  unfold Grids.Batch.gap
  field_simp
  ring

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
