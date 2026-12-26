module

public import BeyondBox.Dimension.Exponent

/-!
# Eventual atom and mesh estimates at every subcritical exponent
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

theorem atom_bound (hs : s < exponent F.d) :
    ∀ᶠ j : ℕ in atTop, 1/((F.level j).size:ℝ) ≤ 1/(F.level j).R^s := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp F.prime_large
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually (capacity_bound F.degree hs))
  filter_upwards [eventually_gt_atTop k] with l h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  have hj := hk j (by omega)
  have hl := atom (g:=F.step j) hj
  have hp := (F.step j).count_pos
  exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr hp)
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (F.level j).hp))).trans hl

theorem mesh_bound (hs : s < 1) :
    ∀ᶠ j : ℕ in atTop, (F.level j).R^2 ≤ (F.step j).X^(1-s) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp F.prime_large
  have hh := sub_pos.mpr hs
  filter_upwards [ht.eventually (log_square hh)] with j hj
  let g := F.step j
  have h₁ : 1 ≤ log g.P := le_trans (one_le_pow₀ g.base) g.depth
  exact g.depth.trans (le_trans (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0))
    (le_trans hj (rpow_le_rpow g.pos.le g.xp hh.le)))

theorem localized (h₀ : 0 < t) (hn : t ≤ 1/(F.level n).R) :
    ∃ j ≥ n, 1/(F.level (j+1)).R ≤ t ∧ t ≤ 1/(F.level j).R := by
  have h₁ : (F.level n).R ≤ 1/t := by
    rw [le_div_iff₀ h₀,mul_comm]
    exact (le_div_iff₀ (F.level n).rp).mp hn
  obtain ⟨j,hl,hu⟩ := crosses (f:=fun j => (F.level (j+n)).R) (x:=1/t)
    (by simpa using h₁) ((tendsto_add_atTop_iff_nat n).mpr F.large |>.eventually
      (eventually_gt_atTop (1/t)) |>.exists)
  rw [show j+1+n=j+n+1 by omega] at hu
  refine ⟨j+n,by omega,?_,?_⟩
  · rw [div_lt_iff₀ h₀] at hu
    rw [div_le_iff₀ (F.level _).rp,mul_comm]
    exact hu.le
  rw [le_div_iff₀ h₀] at hl
  rw [le_div_iff₀ (F.level _).rp,mul_comm]
  exact hl

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
