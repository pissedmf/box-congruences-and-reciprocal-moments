module

public import BeyondBox.DivisorPoisson.Arithmetic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform dyadic band tails at every strict subcritical cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real DivisorProfile MeasureTheory Filter

theorem small_sums {f : ℕ → ℝ} (h : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (∑ j ∈ Ico k m, f j) ≤ ε := by
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h ε hε
  filter_upwards [eventually_gt_atTop (s.sup id)] with k hk
  intro m
  refine (le_abs_self _).trans (hs _ ?_).le
  refine disjoint_left.mpr fun j hj hj' => ?_
  exact hk.not_ge ((mem_Ico.mp hj).1.trans (le_sup (f := id) hj'))

theorem before_stop {b X : ℝ} (hb : 0 < b) (hX : 1 ≤ log X)
    {j : ℕ} (hj : j < stopBand b X) : (2:ℝ)^j ≤ (log X)^b := by
  have hl := Real.one_le_rpow hX hb.le
  have hn : 1 ≤ ⌊(log X)^b⌋₊ := Nat.le_floor (by simpa)
  have h := (Nat.pow_le_pow_right (by norm_num : (0:ℕ) < 2) (Nat.le_of_lt_succ hj)).trans
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt hn))
  exact le_trans (by exact_mod_cast h) (Nat.floor_le (zero_le_one.trans hl))

namespace Rates

variable {r : ℕ} {b C c D : ℝ} (p : Rates r b C)

theorem summable_depth {u : ℝ} (hu : 0 < u) :
    Summable (fun k => exp (-u * p.depth k)) := by
  let t := exp (-u * log 2 / p.A)
  have ht : t < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) (log_pos (by norm_num))) p.Apos)
  have hs := (summable_geometric_of_lt_one (exp_pos _).le ht).mul_left (exp u)
  refine Summable.of_norm_bounded hs ?_
  intro k
  rw [Real.norm_of_nonneg (exp_pos _).le]
  change _ ≤ exp u * exp (-u * log 2 / p.A) ^ k
  rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
  have hh := (div_lt_iff₀' p.Apos).mpr (p.depth_upper k)
  rw [show (k:ℝ) * (-u * log 2 / p.A) = -(u * ((k:ℝ) * log 2 / p.A)) by ring]
  linarith [mul_lt_mul_of_pos_left hh hu]

theorem error_summable (D : ℝ) : Summable (p.error D) := by
  have he : Summable (fun k => exp (-(p.depth k:ℝ))) := by
    simpa only [neg_one_mul] using p.summable_depth (u := 1) zero_lt_one
  have hr : Summable (fun k : ℕ => ((2:ℝ)^k)⁻¹) := by
    simpa only [inv_pow] using summable_geometric_of_lt_one (r := (2:ℝ)⁻¹)
      (by norm_num) (by norm_num)
  exact he.add (((hr.mul_left 3).add he).add
    ((he.add (p.summable_depth p.loss_pos)).mul_left D))

theorem bound_summable : Summable (gridBound p.m) :=
  (summable_geometric_of_lt_one (margin_pos _).le (margin_lt p.hm)).mul_left _

include p in
theorem bandTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ} (h : UniformInteger μ n) (F : Ford D) (H : Harper C c) :
    BandTail μ n r b := by
  intro ε hε δ hδ
  obtain ⟨K,hK⟩ := eventually_atTop.mp (p.eventually_integer μ F H)
  filter_upwards [small_sums p.bound_summable hε, small_sums (p.error_summable D) hδ,
    eventually_ge_atTop K] with k hk hk' hkK
  filter_upwards [h, eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hX hX1 hL
  let bad (j : ℕ) := {ω | gridBound p.m j < bandNorm j (divFT r X (n X ω))}
  have hin : {ω | ε < tailSum b X k (divFT r X (n X ω))} ⊆
      ⋃ j ∈ Ico k (stopBand b X), bad j := by
    intro ω hω
    by_contra he
    apply not_lt_of_ge (le_trans (sum_le_sum ?_) (hk (stopBand b X))) hω
    intro j hj
    exact le_of_not_gt fun hgt => he (Set.mem_iUnion₂.mpr ⟨j,hj,hgt⟩)
  refine (measureReal_mono (μ := μ) hin (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((sum_le_sum ?_).trans (hk' _)))
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  exact hK j (hkK.trans hl) X hX1 hL (before_stop (by linarith [p.hb]) hL hu)
    (n X) hX.1 hX.2.1 hX.2.2

end Rates

/-- C09, equation (tail), from the two published prime estimates. -/
theorem divisor_band_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℝ → Ω → ℕ} {r : ℕ} {b C c D : ℝ}
    (F : Ford D) (H : Harper C c) (h : UniformInteger μ n)
    (hr : 0 < r) (hb : 1 < b) (hb' : b < log (↑(r+1:ℕ))) :
    BandTail μ n r b := by
  obtain ⟨p⟩ := rates_nonempty hr hb hb' H.bound
  exact p.bandTail h F H

end BeyondBox.DivisorPoisson
