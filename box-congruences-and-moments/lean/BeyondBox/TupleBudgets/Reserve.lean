module

public import BeyondBox.TupleBudgets.Slots
public import BeyondBox.TupleBudgets.Rounding

/-!
# The reserve absorbs the weight and sieve losses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

open BeyondBox.MarkedComparison BeyondBox.LocalTitchmarsh

theorem absorb_constant (C : ℝ) (d : ℕ) {η : ℝ} (h : 0 < η) :
    ∀ᶠ L : ℝ in atTop, C * (log L)^d ≤ L^η := by
  have hh : 0 < η/2 := by positivity
  filter_upwards [(tendsto_rpow_atTop hh).eventually_ge_atTop C,
    absorb_log_power d hh, eventually_ge_atTop (1:ℝ)] with L h₁ h₂ hL
  have hp := zero_lt_one.trans_le hL
  rw [Real.rpow_zero, one_mul] at h₂
  refine (mul_le_mul h₁ h₂ (pow_nonneg (log_nonneg hL) _) (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [← Real.rpow_add hp, add_halves]

theorem reserve_eventually {K : ℕ} (hk : 0 < K) {η : ℝ} (hη : 0 < η) (hu : η ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ J : Fin 4 → ℕ,
      |((∑ r, J r : ℕ):ℝ) * log 2 - η * log L| ≤ 5 * log 2 →
      (∏ r, listShare K (J r)) ≤ L ^ (-(3*η/4)) := by
  let d := Fintype.card (Fin 4) * (K-1)
  let C : ℝ := 8 / log 2
  let B := exp (5*log 2)
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    absorb_constant (B * C^d) d (show 0 < η/4 by positivity)] with L hL hl ha
  intro J hJ
  let N := ∑ r, J r
  have hp := zero_lt_one.trans_le hL
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hn : 1 + (N:ℝ) ≤ C * log L := by
    unfold C N
    rw [div_mul_eq_mul_div, le_div_iff₀ h₂]
    linarith [(abs_le.mp hJ).2, mul_le_mul_of_nonneg_right hu (log_nonneg hL),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hb : (1/2:ℝ)^N ≤ B * L^(-η) := (geometric_bounds hp hJ).2
  refine (reserve_bound hk J).trans ?_
  rw [div_eq_mul_inv, ← inv_pow, ← one_div]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hn d) hb
    (by positivity) (pow_nonneg ((by positivity : (0:ℝ) ≤ 1 + N).trans hn) _)).trans ?_
  calc
    _ = (B * C^d * log L^d) * L^(-η) := by ring
    _ ≤ L^(η/4) * L^(-η) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by rw [← Real.rpow_add hp, show η/4 + -η = -(3*η/4) by ring]

variable {ι : Type*} [Fintype ι]

/-- All other reserve conditions can only decrease the share.
One actual coordinate, in any position after reordering, suffices. -/
def entry (D : Box ι) (j : Option ι) : Plan := j.elim D.large D.rest

theorem one_reserve (D : Box ι) (K : ℕ) (j : Option ι) :
    D.shareFor K (Sum.inr : Fin 4 → Lists) ≤
      ∏ r : Fin 4, listShare K ((entry D j).L (Sum.inr r)).card := by
  let f (i : Option ι) := ∏ r : Fin 4, listShare K ((entry D i).L (Sum.inr r)).card
  have he : D.shareFor K (Sum.inr : Fin 4 → Lists) = ∏ i, f i := by
    rw [Fintype.prod_option]; rfl
  rw [he,← mul_prod_erase _ f (mem_univ j)]
  refine mul_le_of_le_one_right (prod_nonneg fun _ _ => listShare_nonneg _ _) ?_
  exact prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => listShare_nonneg _ _)
    (fun _ _ => prod_le_one₀ (fun _ _ => listShare_nonneg _ _)
      (fun _ _ => listShare_le_one _ _))

/-- A reserve slot family in one genuine coordinate. -/
structure Witness (D : Box ι) (L η : ℝ) where
  layout : Layout ι
  i : ι
  j : Option ι
  a : ℝ
  lists : ∀ r, (entry D j).L (Sum.inr r) = layout.indices (true,i,r)
  lower : 8 * η ≤ a
  start : layout.mid i = L^(a-2*η)
  stop : layout.top i = L^(a-η)
  cap : layout.top i ≤ (2:ℝ)^layout.cap

theorem reserve_share (ι : Type*) [Fintype ι] {K : ℕ} (hk : 0 < K)
    {η : ℝ} (hη : 0 < η) (hu : η ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ D : Box ι, Witness D L η →
      D.shareFor K (Sum.inr : Fin 4 → Lists) ≤ L ^ (-(3*η/4)) := by
  filter_upwards [reserve_eventually hk hη hu, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (5*log 2/η)] with L h hL hx
  intro D w
  refine (one_reserve D K w.j).trans (h _ ?_)
  simp_rw [w.lists]
  exact reserve_cards w.layout w.i hL w.lower (by linarith [(div_le_iff₀ hη).mp hx])
    w.start w.stop w.cap

end BeyondBox.TupleBudgets
