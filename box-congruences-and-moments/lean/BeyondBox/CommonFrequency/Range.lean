module

public import BeyondBox.CommonFrequency.Scales

/-!
# Power comparisons for the shrinking target regime
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Filter Real

def suitable (N q : ℕ) : Prop :=
  (N : ℝ)^(1.551 : ℝ)/4 ≤ q ∧ (q : ℝ) ≤ 33 * (N : ℝ)^(1.551 : ℝ)

theorem low_power {N q : ℕ} (h : suitable N q) {a : ℝ} (ha : 0 ≤ a) :
    (N:ℝ)^(1.551*a) ≤ 4^a * (q:ℝ)^a := by
  rw [rpow_mul (by positivity),← mul_rpow (by norm_num) (by positivity)]
  exact rpow_le_rpow (by positivity) (by linarith only [h.1]) ha

theorem high_power {N q : ℕ} (h : suitable N q) {a : ℝ} (ha : 0 ≤ a) :
    (q:ℝ)^a ≤ 33^a * (N:ℝ)^(1.551*a) := by
  rw [rpow_mul (by positivity),← mul_rpow (by norm_num) (by positivity)]
  exact rpow_le_rpow (by positivity) h.2 ha

theorem test_range {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, suitable N q →
      2*N ≤ lengthTest q ∧
      (q:ℝ)^(0.2:ℝ) * q * q^2 * 32 < (N:ℝ)^(4.97:ℝ) ∧
      ∀ t : ℝ, s/2 ≤ t → t ≤ 2*s →
      minTest q ≤ ⌊t * (q:ℝ) * (N:ℝ)^(-1.1:ℝ)⌋₊ ∧
      ⌊t * (q:ℝ) * (N:ℝ)^(-1.1:ℝ)⌋₊ ≤ maxTest q := by
  filter_upwards [eventually_gt_atTop 0,
    gap (show (1:ℝ) < 1.551*0.645 by norm_num) (2*4^(0.645:ℝ)),
    gap (show (1.551:ℝ)*3.2 < 4.97 by norm_num) (32*33^(3.2:ℝ)),
    gap (show (1.551:ℝ)*0.2906 < 1.551 + (-1.1) by norm_num)
      (8*33^(0.2906:ℝ)/s),
    gap (show (1.551:ℝ)+(-1.1) < 1.551*0.2909 by norm_num)
      (66*s*4^(0.2909:ℝ))] with N hp hl hc hr hR
  intro q h
  have hn : (0:ℝ) < N := by exact_mod_cast hp
  have hq : (0:ℝ) < q := lt_of_lt_of_le (by positivity) h.1
  rw [rpow_one] at hl
  rw [rpow_add hn 1.551] at hr hR
  refine ⟨?_,?_,?_⟩
  · refine Nat.le_floor ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^(0.645:ℝ) by positivity)
    linarith only [hl,low_power h (show (0:ℝ) ≤ 0.645 by norm_num)]
  · have hh := high_power h (show (0:ℝ) ≤ 3.2 by norm_num)
    rw [show (3.2:ℝ) = 0.2+1+2 by norm_num,rpow_add hq,rpow_add hq 0.2,rpow_one,
      rpow_two] at hh
    linarith only [hh,hc]
  intro t ht ht'
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul ht h.1 (by positivity)
    (by linarith : 0 ≤ t)) (show (0:ℝ) ≤ (N:ℝ)^(-1.1:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul ht' h.2 (by positivity)
    (by positivity)) (show (0:ℝ) ≤ (N:ℝ)^(-1.1:ℝ) by positivity)
  constructor
  · refine Nat.floor_mono ?_
    have hh := high_power h (show (0:ℝ) ≤ 0.2906 by norm_num)
    rw [div_mul_eq_mul_div,div_lt_iff₀ hs] at hr
    linarith only [hh,hr,h₁]
  · refine Nat.floor_mono ?_
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^(0.2909:ℝ) by positivity)
    linarith only [low_power h (show (0:ℝ) ≤ 0.2909 by norm_num),hR,
      mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 4^(0.2909:ℝ) by positivity)]

end BeyondBox.CommonFrequency
