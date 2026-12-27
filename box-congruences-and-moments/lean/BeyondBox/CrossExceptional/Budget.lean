module

public import BeyondBox.CrossExceptional.Radical
public import BeyondBox.TwistFrames.Growth
public import BeyondBox.CrossSmall.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Uniform allowance for exceptional groups
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossExceptional


structure Budget (A B : ℤ) (K : ℝ) (P : ℕ) (t L : ℝ) : Prop where
  large : 2 ≤ L
  power : L^32 = t
  threshold : CrossSmall.threshold A B P ≤ t
  small : CrossSmall.C P ≤ L
  k : 8*K ≤ L
  radical : Box A B t (CrossSmall.C P) L
  harmonic : 1 + log (t^1000) ≤ L^2
  dyadic : 1 + log (t^270) / log 2 ≤ L^2
  divisors : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ t^4000 → (n.divisors.card:ℝ) ≤ L
  roots : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ t^4000 → ((TwistFrames.rootSet A B n).card:ℝ) ≤ L

variable {A B : ℤ} {K t L : ℝ} {P : ℕ}

theorem Budget.one (D : Budget A B K P t L) : 1 ≤ L := by linarith [D.large]
theorem Budget.pos (D : Budget A B K P t L) : 0 < L := zero_lt_one.trans_le D.one

private theorem absorb {C : ℝ} (ht : 0 < t) (hc : C ≤ t^(1/64:ℝ))
    {q : ℕ} (h : (q:ℝ) ≤ t^4000) : C * (q:ℝ)^(1/256000:ℝ) ≤ t^(1/32:ℝ) := by
  refine (mul_le_mul hc (rpow_le_rpow (by positivity) h (by norm_num))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← rpow_natCast_mul ht.le, ← rpow_add ht]
  norm_num

theorem budget_eventually (hd : 4*A^3+27*B^2 ≠ 0) (M : Models A B)
    (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality) (K : ℝ) (hP : 0 < P) :
    ∀ᶠ t : ℝ in atTop, Budget A B K P t (t^(1/32:ℝ)) := by
  have he : (0:ℝ) < 1/256000 := by norm_num
  have he' : (0:ℝ) < 1/32 := by norm_num
  obtain ⟨C,_,hc⟩ := BoxMoments.Pairing.divisor_subpower he
  obtain ⟨R,_,hr⟩ := TwistRootBounds.concrete_root_bound hd _ he
  have h (c : ℝ) := (tendsto_rpow_atTop he').eventually (eventually_ge_atTop c)
  have h' (c : ℝ) := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).eventually
    (eventually_ge_atTop c)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (CrossSmall.threshold A B P), h (CrossSmall.C P), h (8*K),
    h 32001, h (1+8640/log 2), h' C, h' R, box_eventually hd M v (CrossSmall.C_pos hP) he']
    with t ht ht' hP' hk hL hL' hC hR hB
  have h1 : 1 ≤ t^(1/32:ℝ) := (by norm_num : (1:ℝ) ≤ 32001).trans hL
  have h0 := zero_le_one.trans h1
  have hl : log t ≤ 32 * t^(1/32:ℝ) := by linarith [log_le_rpow_div ht.le he']
  refine ⟨(by norm_num : (2:ℝ) ≤ 32001).trans hL,?_,ht',hP',hk,hB,?_,?_,?_,?_⟩
  · rw [← rpow_mul_natCast ht.le]
    norm_num
  · rw [log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hL h0]
  · rw [log_pow]
    push_cast
    have h2 := log_pos (by norm_num : (1:ℝ)<2)
    have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl
      (by norm_num : (0:ℝ) ≤ 270)) h2.le
    rw [div_eq_mul_inv] at hL' h3 ⊢
    rw [div_eq_mul_inv _ (log 2)] at h3
    linarith [mul_le_mul_of_nonneg_right hL' h0]
  · exact fun q hq hq' => (hc q hq).trans (absorb ht hC hq')
  · exact fun q hq hq' => (hr q hq).trans (absorb ht hR hq')

end BeyondBox.CrossExceptional
