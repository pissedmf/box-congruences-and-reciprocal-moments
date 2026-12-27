module

public import BeyondBox.HyperTranslate.Rates
public import BeyondBox.HyperTranslate.Variance

/-!
# The three variance exponents and the exceptional proportion at scale 11/10
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion

structure Standard (q H K : ℕ → ℕ) (a : ℕ → ℤ) : Prop where
  going : Tendsto q atTop atTop
  side : logScale q H (7/11)
  targets : logScale q K (3/10)
  unit : ∀ᶠ n in atTop, IsCoprime (a n) (q n:ℤ)

def VarianceExponent (q H K : ℕ → ℕ) (a : ℕ → ℤ) (v : ℝ) : Prop :=
  AtMost q (fun n => second (a n) (q n) (H n) (K n) / (q n:ℝ)^2) v

variable {q H K : ℕ → ℕ} {a : ℕ → ℤ} {L : ℕ → ℝ}

theorem Standard.rates (s : Standard q H K a) :
    Rate q (fun n => (H n:ℝ)) (7/11) ∧ Rate q (fun n => (K n:ℝ)) (3/10) ∧
      Rate q (fun n => (q n:ℝ)) 1 :=
  ⟨rate_nat s.going s.side (by norm_num), rate_nat s.going s.targets (by norm_num),
    rate_base s.going⟩

theorem Standard.parameters (s : Standard q H K a) :
    ∀ᶠ n in atTop, 1 < q n ∧ IsCoprime (a n) (q n:ℤ) ∧
      0 < K n ∧ K n < H n ∧ H n < q n := by
  obtain ⟨h,k,_⟩ := s.rates
  filter_upwards [s.going.eventually (eventually_gt_atTop 1),s.unit,k.pos,
    k.smaller h (by norm_num),s.side.lt s.going (by norm_num)] with n hn ha hk ht hh
  exact ⟨hn,ha,Nat.cast_pos.mp hk,Nat.cast_lt.mp ht,hh⟩

theorem Standard.mass_rate (s : Standard q H K a) :
    Rate q (fun n => mass (q n) (H n) (H n)) (3/11) := by
  have hm := (s.rates.1.mul s.rates.1).div s.rates.2.2
  exact hm.relabel (by norm_num)

theorem prime_column (s : Standard q H K a)
    (hp : ∀ᶠ n in atTop, Nat.Prime (q n)) (hl : Subpower L) (h : ShortBound L errorWeil) :
    VarianceExponent q H K a (1/22) := by
  obtain ⟨hs,hk,hq⟩ := s.rates
  have h₁ := (hs.pow 2).div (hq.mul hk)
  have h₂ := (hs.pow 4).div ((hq.pow 2).mul hq.sqrt)
  have hv := ((rate_loss (varLoss_subpower hl) s.going).mul (h₁.add h₂)).relabel
    (show _ = (1:ℝ)/22 by norm_num)
  refine hv.bound ?_ le_rfl
  · filter_upwards [s.parameters,hp] with n hn hn'
    obtain ⟨_,ha,hk,hu,hh⟩ := hn
    exact prime_variance hl h hn' ha hh.le hk (hu.trans hh)

theorem composite_column (s : Standard q H K a) (hl : Subpower L)
    (h : ShortBound L errorWeil) (hw : PointBound) :
    VarianceExponent q H K a (4/33) := by
  obtain ⟨hs,hk,hq⟩ := s.rates
  have h₁ := (hs.pow 2).div (hq.mul hk)
  have h₂ := (hs.realPow (10/3)).div (hq.pow 2)
  have h₃ := (hs.pow 4).div ((hq.pow 2).mul (hk.pow 2))
  have hv := ((rate_loss (varLoss_subpower hl) s.going).mul ((h₁.add h₂).add h₃)).relabel
    (show _ = (4:ℝ)/33 by norm_num)
  refine hv.bound ?_ le_rfl
  · filter_upwards [s.parameters] with n hn
    obtain ⟨hqn,ha,hkn,hu,hh⟩ := hn
    exact unconditional_variance hl h hw hqn ha (hkn.trans hu) hkn (hu.trans hh).le

theorem Standard.bh_rate (s : Standard q H K a) (hl : Subpower L) :
    Rate q (fun n => varLoss L (q n) * ((H n:ℝ)^2/(q n*K n) +
      (H n:ℝ)^3/(q n:ℝ)^2 + (H n:ℝ)^4/((q n:ℝ)^2*(K n:ℝ)^2))) (-3/110) := by
  obtain ⟨hs,hk,hq⟩ := s.rates
  have h₁ := (hs.pow 2).div (hq.mul hk)
  have h₂ := (hs.pow 3).div (hq.pow 2)
  have h₃ := (hs.pow 4).div ((hq.pow 2).mul (hk.pow 2))
  exact ((rate_loss (varLoss_subpower hl) s.going).mul ((h₁.add h₂).add h₃)).relabel
    (by norm_num)

theorem conditional_column (s : Standard q H K a) (hl : Subpower L)
    (h : ShortBound L errorBH) : VarianceExponent q H K a (-3/110) := by
  refine (s.bh_rate hl).bound ?_ le_rfl
  filter_upwards [s.parameters] with n hn
  obtain ⟨hqn,ha,hkn,hk,hh⟩ := hn
  exact conditional_variance hl h hqn ha _ hkn (hk.trans hh).le

def badFraction (a : ℤ) (q H K : ℕ) (ε : ℝ) : ℝ :=
  (((range q ×ˢ range q).filter fun p => ε*mass q H H ≤
    |delta a q H H K p.1 p.2|).card:ℝ) / q^2

theorem bad_le {q H : ℕ} (a : ℤ) (hq : 0 < q) (hh : 0 < H) (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    badFraction a q H K ε ≤ (second a q H K / (q:ℝ)^2) / (ε*mass q H H)^2 := by
  let S := range q ×ˢ range q
  let T := S.filter fun p => ε*mass q H H ≤ |delta a q H H K p.1 p.2|
  let f := fun p : ℕ × ℕ => delta a q H H K p.1 p.2 ^ 2
  have ht : (T.card:ℝ) * (ε*mass q H H)^2 ≤ ∑ p ∈ S, f p := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _))
    exact fun p hp => (pow_le_pow_left₀
      (show 0 ≤ ε*mass q H H by unfold mass; positivity) (mem_filter.mp hp).2 2).trans_eq
        (sq_abs _)
  rw [le_div_iff₀ (by unfold mass; positivity), badFraction, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [S,f,sum_product,second] using ht

theorem bad_exponent (s : Standard q H K a) (hl : Subpower L) (h : ShortBound L errorBH)
    {ε : ℝ} (hε : 0 < ε) :
    AtMost q (fun n => badFraction (a n) (q n) (H n) (K n) ε) (-63/110) := by
  have hv := (s.bh_rate hl).div (((rate_const s.going hε).mul s.mass_rate).pow 2)
  refine hv.bound ?_ (by norm_num)
  filter_upwards [s.parameters] with n hn
  obtain ⟨hqn,ha,hkn,hk,hh⟩ := hn
  exact (bad_le (a n) hqn.le (hkn.trans hk) (K n) hε).trans
    (div_le_div_of_nonneg_right (conditional_variance hl h hqn ha _ hkn (hk.trans hh).le)
      (sq_nonneg _))


end BeyondBox.HyperTranslate
