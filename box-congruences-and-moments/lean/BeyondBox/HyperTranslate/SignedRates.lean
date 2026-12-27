module

public import BeyondBox.HyperTranslate.Rates
public import BeyondBox.HyperTranslate.Signed

/-!
# Savings at the endpoint denominator
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion
open scoped Topology

variable {q U H K : ℕ → ℕ} {η ρ b c : ℝ} {L : ℕ → ℝ}

theorem mass_rate (hq : Tendsto q atTop atTop) (hu : logScale q U b)
    (hh : logScale q H b) (hb : 0 < b) :
    Rate q (fun n => mass (q n) (U n) (H n)) (2*b-1) := by
  exact (((rate_nat hq hu hb).mul (rate_nat hq hh hb)).div (rate_base hq)).relabel (by ring)

/-- Both terms of the one-coordinate upper bound have exponent 9/31 here. -/
theorem row_terms_rate (hq : Tendsto q atTop atTop) (hu : logScale q U (20/31))
    (hh : logScale q H (20/31)) (hk : logScale q K (9/31)) :
    Rate q (fun n => mass (q n) (U n) (H n) +
      mass (q n) (U n) (H n) ^ 2 / K n) (9/31) := by
  have hm := mass_rate hq hu hh (by norm_num)
  exact (hm.add ((hm.pow 2).div (rate_nat hq hk (by norm_num)))).relabel (by norm_num)

theorem lost_rate (hl : Subpower L) (hq : Tendsto q atTop atTop)
    (hu : logScale q U (20/31)) (hh : logScale q H (20/31)) (hk : logScale q K (9/31))
    (η : ℝ) :
    Rate q (fun n => lostPairs L (q n) (U n) (H n) (K n) η) (7/31-η) := by
  have hd := (rate_const hq (show (0:ℝ)<3 by norm_num)).add (rate_loss subpower_tauMax hq)
  have hr := (rate_loss (rowLoss_subpower hl) hq).mul (rate_const hq (show (0:ℝ)<2 by norm_num))
  exact ((hd.mul (hr.mul (row_terms_rate hq hu hh hk))).div
    ((rate_base hq).realPow (2/31+η))).relabel (by norm_num; ring)

theorem high_rate (hl : Subpower L) (hq : Tendsto q atTop atTop)
    (hu : logScale q U (20/31)) (hh : logScale q H (20/31)) (hk : logScale q K (9/31))
    (η : ℝ) :
    Rate q (fun n => highCost L (q n) (U n) (H n) (K n) η) (7/31-η) := by
  have hp := rate_base hq
  have hd := ((rate_const hq (show (0:ℝ)<4 by norm_num)).mul hp).div
    ((hp.realPow (13/31+η)).mul (rate_nat hq hh (by norm_num)))
  exact (((rate_loss (rowLoss_subpower hl) hq).mul hd).mul
    (row_terms_rate hq hu hh hk)).relabel (by ring)

theorem low_rate (hl : Subpower L) (hq : Tendsto q atTop atTop)
    (hu : logScale q U (20/31)) (hh : logScale q H (20/31)) (hk : logScale q K (9/31))
    (η : ℝ) :
    Rate q (fun n => lowCost L (q n) (U n) (H n) (K n) η) (7/31-η) := by
  have hf := (rate_const hq (show (0:ℝ)<4 by norm_num)).mul ((rate_base hq).realPow (7/31-η))
  have hm := (mass_rate hq hu hh (by norm_num)).div (rate_nat hq hk (by norm_num))
  have hs := (rate_const hq (show (0:ℝ)<9 by norm_num)).mul (rate_loss (smallLoss_subpower hl) hq)
  exact (hf.mul ((hs.mul hm).pow 2)).relabel (by push_cast; ring)

theorem cap_rate (hl : Subpower L) (hq : Tendsto q atTop atTop)
    (hu : logScale q U (20/31)) (hh : logScale q H (20/31)) (hk : logScale q K (9/31))
    (hη : η < 1/31) (ρ : ℝ) :
    Rate q (fun n => rowCap L (q n) (U n) (H n) (K n) η ((q n:ℝ)^(7/31-ρ+ρ/2)))
      (max (7/31-ρ/2) (7/31-η)) := by
  have hb := ((rate_base hq).realPow (7/31-ρ+ρ/2)).relabel
    (show (7/31-ρ+ρ/2)*1 = 7/31-ρ/2 by ring)
  have h₀ := hb.add (lost_rate hl hq hu hh hk η)
  have h₁ := (h₀.add (high_rate hl hq hu hh hk η)).relabel
    (max_eq_left (le_max_right _ _))
  have hblock := (h₁.add (low_rate hl hq hu hh hk η)).relabel
    (max_eq_left (le_max_right _ _))
  have ht := (rate_loss subpower_budget.envelope hq).mul hblock
  have hm := (mass_rate hq hu hh (by norm_num)).div (rate_nat hq hk (by norm_num))
  have he := (hm.add ((rate_nat hq hh (by norm_num)).div (rate_base hq))).pow 2
  have hd := (rate_const hq (show (0:ℝ)<2 by norm_num)).mul ((rate_loss subpower_tau hq).pow 2)
  refine (hd.mul (ht.add he)).relabel ?_
  rw [mul_zero, zero_add, zero_add, zero_add]
  apply max_eq_left
  refine le_trans ?_ (le_max_right (7/31-ρ/2) (7/31-η))
  norm_num
  linarith

theorem gap_affordable (hq : Tendsto q atTop atTop) (hk : logScale q K (9/31))
    (hη : η < 1/31) :
    ∀ᶠ n in atTop, 2 * (gapScale (q n) η)^2 ≤ K n := by
  have hd := (rate_const hq (show (0:ℝ)<2 by norm_num)).mul
    (((rate_base hq).realPow (2/31+η)).pow 2)
  exact (hd.smaller (rate_nat hq hk (by norm_num)) (by push_cast; linarith)).mono
    (fun _ hn => hn.le)

theorem rowCap_saving (hl : Subpower L) (hq : Tendsto q atTop atTop)
    (hu : logScale q U (20/31)) (hh : logScale q H (20/31)) (hk : logScale q K (9/31))
    (hη : 0 < η) (hη' : η < 1/31) (hρ : 0 < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      rowCap L (q n) (U n) (H n) (K n) η ((q n:ℝ)^(7/31-ρ+ρ/2)) ≤
      ε * ((H n:ℝ) / q n * mass (q n) (U n) (H n)^2) := by
  have ht := ((rate_nat hq hh (by norm_num)).div (rate_base hq)).mul
    ((mass_rate hq hu hh (by norm_num)).pow 2)
  have hs := cap_rate hl hq hu hh hk hη' ρ
  have hv := (rate_const hq hε).mul ht
  refine (hs.smaller hv ?_).mono (fun _ hn => hn.le)
  push_cast
  exact max_lt (by linarith) (by linarith)

end BeyondBox.HyperTranslate
