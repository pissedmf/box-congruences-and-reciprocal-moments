module

public import BeyondBox.SiftTuples.Tilt

/-!
# Local estimates for the two infinite products
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- Use the value one away from primes. The vanishing factor is built into
the definition at primes common to the product and the shift. -/
def weightFactor (N : ℕ) (s : ℤ) (p : ℕ) : ℝ :=
  if p.Prime then
    if (p : ℤ) ∣ s then if p ∣ N then 0 else goodWeight p
    else if p ∣ N then goodWeight p else unitWeight p
  else 1

def singularFactor (q : ℕ) (s : ℤ) (n p : ℕ) : ℝ :=
  if p.Prime then seriesFactor (kind q s p) p n else 1

variable {p : ℕ}

theorem goodWeight_one (hp : Nat.Prime p) : 1 ≤ goodWeight p := by
  rw [goodWeight, le_div_iff₀ (sub_pos.mpr (prime_gt_one hp))]
  linarith

theorem goodWeight_error (hp : Nat.Prime p) : |goodWeight p - 1| ≤ 2 / (p:ℝ) := by
  have hz : (0:ℝ) < p := zero_lt_one.trans (prime_gt_one hp)
  have hd := sub_pos.mpr (prime_gt_one hp)
  rw [abs_of_nonneg (sub_nonneg.mpr (goodWeight_one hp)), goodWeight]
  field_simp
  linarith [show (2:ℝ) ≤ p by exact_mod_cast hp.two_le]

theorem unitWeight_error (hp : Nat.Prime p) : |unitWeight p - 1| ≤ 4 / (p:ℝ)^2 := by
  have hz : (0:ℝ) < p := zero_lt_one.trans (prime_gt_one hp)
  have hd := sub_pos.mpr (prime_gt_one hp)
  have h : (p:ℝ) ≤ 2 * ((p:ℝ) - 1) := by
    linarith [show (2:ℝ) ≤ p by exact_mod_cast hp.two_le]
  rw [unitWeight, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ hz.le h 2]

theorem series_regular_error (hp : Nat.Prime p) (n : ℕ) :
    |seriesFactor .regular p n - 1| ≤ (2 * (n:ℝ)) / (p:ℝ)^2 := by
  have hz : (0:ℝ) < p := zero_lt_one.trans (prime_gt_one hp)
  have hd := sub_pos.mpr (prime_gt_one hp)
  have hu : 0 < 1 - 1 / (p : ℝ) :=
    sub_pos.mpr ((prime_reciprocal hp).2.trans_lt (by norm_num))
  have he : seriesFactor .regular p n - 1 =
      (1 - (1 - 1 / (p:ℝ)) ^ (n-1)) / ((p:ℝ)-1) := by
    rw [seriesFactor]
    generalize (1 - 1 / (p:ℝ)) ^ (n-1) = z
    field_simp
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr (regularFactor_ge_one hp n)), he]
  have hn : (((n-1):ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  refine le_trans (div_le_div_of_nonneg_right (unit_failure hp (n-1)) hd.le) ?_
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hn hz.le) hd.le) ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    (by positivity : (0:ℝ) ≤ n)]

theorem localWeight_le {ι : Type*} {C : ℕ} (hp : Nat.Prime p)
    (k : Kind) (y : ι → Fin (C+1)) : localWeight k p y ≤ goodWeight p := by
  cases k with
  | modulus => exact le_rfl
  | shift =>
    simp only [localWeight]
    split
    · exact le_rfl
    · exact (goodWeight_pos hp).le
  | regular =>
    simp only [localWeight]
    split
    · exact sub_nonneg.mp (weight_gap hp).1
    · exact le_rfl

theorem series_le (hp : Nat.Prime p) (k : Kind) (n : ℕ) :
    seriesFactor k p n ≤ goodWeight p := by
  have hρ := prime_rate hp
  cases k with
  | modulus => exact le_rfl
  | shift =>
    exact le_trans (pow_le_one₀ (sub_nonneg.mpr hρ.2) (sub_le_self _ hρ.1)) (goodWeight_one hp)
  | regular =>
    have hz := zero_lt_one.trans (prime_gt_one hp)
    have hd := sub_pos.mpr (prime_gt_one hp)
    have hu : 0 < 1 - 1 / (p : ℝ) :=
      sub_pos.mpr ((prime_reciprocal hp).2.trans_lt (by norm_num))
    rw [seriesFactor]
    refine le_trans (div_le_div_of_nonneg_right (sub_le_self _
      (div_nonneg (pow_nonneg hu.le _) hz.le)) hu.le) ?_
    unfold goodWeight
    exact le_of_eq (by field_simp)

end BeyondBox.SiftTuples
