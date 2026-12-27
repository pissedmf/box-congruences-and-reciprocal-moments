module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Real sublevel widths from local orders of vanishing
-/

@[expose] public section

noncomputable section

open Finset Filter Real Set
open scoped Classical

namespace BeyondBox.BranchFactors

open scoped Topology
variable {a B : ℕ} {f : ℝ → ℝ}

/-- Local order at most a, including order zero at regular points. -/
def OrderBound (f : ℝ → ℝ) (a : ℕ) : Prop :=
  ∀ x : ℝ, ∃ (e : ℕ) (g : ℝ → ℝ), e ≤ a ∧ ContinuousAt g x ∧ g x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, f y = (y-x)^e * g y

theorem OrderBound.local_bound (hf : OrderBound f a) (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, |y-x|^a ≤ C * |f y| := by
  obtain ⟨e,g,he,hg,hx,heq⟩ := hf x
  have hp := abs_pos.mpr hx
  have hu : ∀ᶠ y in 𝓝 x, |g x|/2 < |g y| :=
    hg.abs.eventually (lt_mem_nhds (by linarith : |g x|/2 < |g x|))
  have ht : ∀ᶠ y in 𝓝 x, |y-x| < 1 :=
    (continuousAt_id.sub continuousAt_const).abs.eventually
      (gt_mem_nhds (by simp : |id x - x| < (1:ℝ)))
  refine ⟨(|g x|/2)⁻¹,by positivity,?_⟩
  filter_upwards [heq,hu,ht] with y hy hg' ht'
  rw [hy,abs_mul,abs_pow,le_inv_mul_iff₀ (by positivity),mul_comm (|g x|/2)]
  exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) ht'.le he)
    hg'.le (by positivity) (by positivity)

theorem OrderBound.uniform (hf : OrderBound f a) :
    ∃ (C : ℝ) (S : Finset ℝ), 0 < C ∧ ∀ y ∈ Set.Icc (-1:ℝ) 1, ∃ x ∈ S,
      |y-x|^a ≤ C * |f y| := by
  choose c hc hh using hf.local_bound
  let U := fun x => {y : ℝ | |y-x|^a ≤ c x * |f y|}
  obtain ⟨S,_,hs⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).elim_nhds_subcover U
    (fun x _ => hh x)
  refine ⟨1 + ∑ x ∈ S, c x,S,add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun i _ => (hc i).le),?_⟩
  intro y hy
  obtain ⟨x,hx,hu⟩ := mem_iUnion₂.mp (hs hy)
  refine ⟨x,hx,le_trans hu (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
  exact (single_le_sum (f := c) (fun i _ => (hc i).le) hx).trans
    (le_add_of_nonneg_left zero_le_one)

/-- A compact choice of angular windows. The argument uses the affine
slope in the unit interval, so it also controls the chart at infinity. -/
theorem OrderBound.windows (hf : OrderBound f a) (ha : 0 < a) (B : ℕ) :
    ∃ (C : ℝ) (S : Finset ℝ), 0 < C ∧ ∀ R : ℝ, 0 < R →
      ∀ y ∈ Set.Icc (-1:ℝ) 1, |f y| * R^B ≤ 1 →
      ∃ x ∈ S, |y-x| ≤ C * R ^ (-(B:ℝ)/a) := by
  obtain ⟨C,S,hC,hS⟩ := hf.uniform
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  refine ⟨C ^ (1/(a:ℝ)),S,by positivity,?_⟩
  intro R hR y hy h
  obtain ⟨x,hx,he⟩ := hS y hy
  have hl : |y-x|^a ≤ C / R^B := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
      (by rw [mul_assoc]; exact mul_le_of_le_one_right hC.le h)
  refine ⟨x,hx,?_⟩
  have hr := rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ 1 / (a:ℝ))
  rw [← rpow_natCast_mul (abs_nonneg _),mul_one_div_cancel ha'.ne',rpow_one,
    div_rpow hC.le (by positivity),← rpow_natCast_mul hR.le,← div_eq_mul_one_div,
    div_eq_mul_inv,← rpow_neg hR.le,← neg_div] at hr
  exact hr

end BeyondBox.BranchFactors
