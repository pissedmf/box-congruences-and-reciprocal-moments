module

public import BeyondBox.Avoid.Regular
public import BeyondBox.Limit.Conjecture

/-!
# Extending the eventual type bound by rescaling a rational presentation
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

theorem Regular.power (h : Regular α) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℤ, (b:ℝ)^(-2-ε) < |α-a/b| := by
  filter_upwards [h,tendsto_natCast_atTop_atTop.eventually (log_square he),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with b hb ht hl
  intro a
  have hp := zero_lt_one.trans (show 1 < (b:ℝ) from hl)
  have hg := log_pos hl
  refine lt_of_le_of_lt ?_ (hb a).1
  rw [show (-2-ε:ℝ)= -(↑(2:ℕ)+ε) by norm_num; ring,rpow_neg hp.le,
    rpow_add hp,rpow_natCast,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ht (by positivity))

theorem Regular.type (h : Regular α) : Limit.Diophantine α := by
  intro ε he
  obtain ⟨B,hB⟩ := eventually_atTop.1 (h.power he)
  have hp : 0 < B+1 := by omega
  refine ⟨((B+1:ℕ):ℝ)^(-2-ε),by positivity,?_⟩
  intro q hq a
  have hb : B ≤ (B+1)*q := by nlinarith
  have ht := hB _ hb ((B+1:ℕ)*a)
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Int.cast_mul,Int.cast_natCast,
    mul_div_mul_left _ _ (show ((B+1:ℕ):ℝ) ≠ 0 by positivity)] at ht
  exact ht.le

theorem Regular.irrational (h : Regular α) : Irrational α := h.type.below.1

theorem Regular.squarefree (h : Regular α) :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℤ, |α-a/b| ≤ 1/(b:ℝ)^2 →
      ∀ u v : ℕ, b = u*v^2 → (b:ℝ) ≤ u*(log b)^4 := by
  filter_upwards [h] with b hb a ha u v hv
  have ht := (hb a).2 ha v (hv ▸ dvd_mul_left _ _)
  calc
    _ = (u:ℝ)*v^2 := by exact_mod_cast hv
    _ ≤ (u:ℝ)*((log b)^2)^2 := by gcongr
    _ = _ := by ring

end Cantor

end Correlation

end BeyondBox.Pairs
