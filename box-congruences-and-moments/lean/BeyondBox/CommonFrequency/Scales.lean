module

public import BeyondBox.CommonFrequency.Exceptional
public import BeyondBox.CommonFrequency.Loss

/-!
# A single rational variance test for the centered application
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Filter Real

theorem scale_sizes :
    ∀ᶠ q : ℕ in atTop, 0 < minTest q ∧ minTest q ≤ maxTest q ∧
      maxTest q ≤ 2*lengthTest q ∧ 2*lengthTest q ≤ q ∧
      (2*lengthTest q)*maxTest q ≤ q ∧
      (↑(2*lengthTest q : ℕ) : ℝ)^2 * maxTest q ≤
        (q : ℝ)^(0.0001 : ℝ)*q*(minTest q : ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,
    gap (show (0:ℝ) < 0.2906 by norm_num) 2,
    gap (show (0.645:ℝ) < 1 by norm_num) 2,
    gap (show (0.645:ℝ) + 0.2909 < 1 by norm_num) 2,
    gap (show (0.645:ℝ)*2 + 0.2909 < 0.0001 + 1 + 0.2906*2 by norm_num) 16]
    with q hq h0 h1 h2 h3
  have ho : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp := zero_lt_one.trans_le ho
  rw [rpow_zero,mul_one] at h0
  rw [rpow_one] at h1
  rw [rpow_one,rpow_add hp] at h2
  rw [rpow_add hp,rpow_add hp (0.0001+1),rpow_add hp 0.0001,rpow_one,
      rpow_mul hp.le 0.645,rpow_mul hp.le 0.2906] at h3
  norm_num at h3
  have hH : ((2*lengthTest q : ℕ) : ℝ) ≤ 2*(q : ℝ)^(0.645 : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have hM : (maxTest q : ℝ) ≤ (q : ℝ)^(0.2909 : ℝ) := Nat.floor_le (by positivity)
  have hm : (q : ℝ)^(0.2906 : ℝ) ≤ 2*(minTest q : ℝ) := by
    unfold minTest
    linarith only [h0,Nat.lt_floor_add_one ((q:ℝ)^(0.2906:ℝ))]
  have hk : ((2*lengthTest q : ℕ) : ℝ) * maxTest q ≤ q := by
    refine (mul_le_mul hH hM (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact h2.le
  refine ⟨Nat.floor_pos.mpr (by linarith only [h0]),
    Nat.floor_mono (rpow_le_rpow_of_exponent_le ho (by norm_num)),
    le_trans (Nat.floor_mono (rpow_le_rpow_of_exponent_le ho
      (show (0.2909:ℝ) ≤ 0.645 by norm_num))) (Nat.le_mul_of_pos_left _ (by decide)),
    by exact_mod_cast hH.trans h1.le,by exact_mod_cast hk,?_⟩
  have hm' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
    (show (0:ℝ) ≤ (q:ℝ)^(0.0001:ℝ)*q by positivity)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hH 2) hM
    (Nat.cast_nonneg _) (by positivity)).trans ?_
  linarith only [h3,hm']

theorem blacklist_size_small :
    ∀ᶠ q : ℕ in atTop, ((blacklist q).card : ℝ) ≤ (q : ℝ)^(0.802 : ℝ) := by
  filter_upwards [scale_sizes,eventually_gt_atTop 0,loss_eventually
    (show 0 < (0.0001:ℝ) by norm_num),
    gap (show (0.0001:ℝ)*10+1 < 0.802+0.2 by norm_num) 88] with q h hq hd ht
  have : NeZero q := ⟨hq.ne'⟩
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hr,hrk,hk,hH,hp',hs⟩ := h
  rw [blacklist,dite_eq_right hq.ne']
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (q : ℝ)^(0.2:ℝ) by positivity)
  refine (flagged_size hd hr hrk hk hH hp' hs 0 _).trans ?_
  rw [rpow_add hp,rpow_add hp 0.802,rpow_mul hp.le,rpow_one] at ht
  norm_num at ht
  linarith only [ht]

theorem blacklist_size :
    ∀ᶠ q : ℕ in atTop, ((blacklist q).card : ℝ) ≤ (q : ℝ)^(0.805 : ℝ) := by
  filter_upwards [blacklist_size_small,eventually_ge_atTop 1] with q h hq
  exact h.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by norm_num))

end BeyondBox.CommonFrequency
