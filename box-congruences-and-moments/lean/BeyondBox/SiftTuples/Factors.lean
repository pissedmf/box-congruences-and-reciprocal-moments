module

public import BeyondBox.SiftTuples.Geometric

/-!
# The exact local factors of the weighted integer model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

section

/-- One column of the geometric model, indexed by coordinates. -/
def column {ι : Type*} [Fintype ι] (p C : ℕ) (y : ι → Fin (C+1)) : ℝ :=
  ∏ i, geo (1 / (p : ℝ)) C (y i)

def fairSigns {ι : Type*} [Fintype ι] (_ : ι → Bool) : ℝ :=
  ∏ _i : ι, (1/2:ℝ)

variable {ι : Type*} [Fintype ι]

theorem column_sum (p C : ℕ) : ∑ y : ι → Fin (C+1), column p C y = 1 := by
  unfold column
  rw [← Fintype.prod_sum]
  simp [geo_sum]

theorem column_nonneg {p C : ℕ} (hp : Nat.Prime p) (y : ι → Fin (C+1)) :
    0 ≤ column p C y := prod_nonneg fun _ _ => geo_nonneg (prime_rate hp) _ _

theorem fairSigns_sum : ∑ b : ι → Bool, fairSigns b = 1 := by
  have h := Fintype.prod_sum (fun (_ : ι) (_ : Bool) => (1/2:ℝ))
  unfold fairSigns
  rw [← h]
  simp

end

/-- The three prime types when the shift and the modulus are coprime. -/
inductive Kind | shift | modulus | regular

def kind (q : ℕ) (s : ℤ) (p : ℕ) : Kind :=
  if p ∣ q then .modulus else if (p : ℤ) ∣ s then .shift else .regular

def goodWeight (p : ℕ) : ℝ := p / ((p:ℝ) - 1)

def unitWeight (p : ℕ) : ℝ := 1 - 1 / ((p:ℝ) - 1) ^ 2

/-- Local factor for a given exponent vector. -/
def localWeight {ι : Type*} {C : ℕ} (k : Kind) (p : ℕ) (y : ι → Fin (C+1)) : ℝ :=
  match k with
  | .modulus => goodWeight p
  | .shift => if y = 0 then goodWeight p else 0
  | .regular => if y = 0 then unitWeight p else goodWeight p

/-- Corresponding Euler factor in the singular series. -/
def seriesFactor (k : Kind) (p n : ℕ) : ℝ :=
  match k with
  | .modulus => goodWeight p
  | .shift => (1 - 1 / (p:ℝ)) ^ (n-1)
  | .regular => (1 - (1 - 1 / (p:ℝ)) ^ (n-1) / p) / (1 - 1 / (p:ℝ))

variable {p C : ℕ} {ι : Type*} [Fintype ι]

theorem prime_gt_one (hp : Nat.Prime p) : (1:ℝ) < p := by exact_mod_cast hp.one_lt

theorem goodWeight_pos (hp : Nat.Prime p) : 0 < goodWeight p :=
  div_pos (zero_lt_one.trans (prime_gt_one hp)) (sub_pos.mpr (prime_gt_one hp))

theorem unitWeight_nonneg (hp : Nat.Prime p) : 0 ≤ unitWeight p := by
  have h : 1 ≤ (p:ℝ) - 1 := by linarith [show (2:ℝ) ≤ p by exact_mod_cast hp.two_le]
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ h))

omit [Fintype ι] in
theorem localWeight_nonneg (hp : Nat.Prime p) (k : Kind) (y : ι → Fin (C+1)) :
    0 ≤ localWeight k p y := by
  cases k <;> simp only [localWeight]
  · split
    · exact (goodWeight_pos hp).le
    · exact le_rfl
  · exact (goodWeight_pos hp).le
  · split
    · exact unitWeight_nonneg hp
    · exact (goodWeight_pos hp).le

theorem regularFactor_ge_one (hp : Nat.Prime p) (n : ℕ) :
    1 ≤ seriesFactor .regular p n := by
  have hu : 0 < 1 - 1 / (p : ℝ) :=
    sub_pos.mpr ((prime_reciprocal hp).2.trans_lt (by norm_num))
  rw [seriesFactor, le_div_iff₀ hu, one_mul]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (pow_le_one₀ hu.le (sub_le_self _ (prime_rate hp).1)) (by positivity)) _

theorem seriesFactor_pos (hp : Nat.Prime p) (k : Kind) (n : ℕ) :
    0 < seriesFactor k p n := by
  cases k with
  | shift =>
    rw [seriesFactor]
    exact pow_pos (sub_pos.mpr ((prime_reciprocal hp).2.trans_lt (by norm_num))) _
  | modulus => exact goodWeight_pos hp
  | regular => exact zero_lt_one.trans_le (regularFactor_ge_one hp n)

theorem zero_column (p : ℕ) (hc : 0 < C) :
    column p C (0 : ι → Fin (C+1)) = (1 - 1 / (p:ℝ)) ^ Fintype.card ι := by
  simp [column, geo_zero _ hc]

theorem binary_expectation {X : Type*} [Fintype X] [Zero X] (u v : ℝ)
    (m : X → ℝ) (hm : ∑ x, m x = 1) :
    (∑ x, (if x = 0 then u else v) * m x) = u * m 0 + v * (1 - m 0) := by
  have ht (x : X) : (if x = 0 then u else v) * m x =
      (if x = 0 then (u-v) * m x else 0) + v * m x := by
    by_cases h : x = 0 <;> simp [h]
    ring
  simp_rw [ht]
  rw [sum_add_distrib, ← mul_sum, hm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  ring

theorem local_expectation [Nonempty ι] (hp : Nat.Prime p) (hc : 0 < C) (k : Kind) :
    (∑ y : ι → Fin (C+1), localWeight k p y * column p C y) =
      seriesFactor k p (Fintype.card ι) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  have hp' := prime_gt_one hp
  have hz : (0:ℝ) < p := by linarith
  have hd : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hu : 0 < 1 - 1 / (p : ℝ) :=
    sub_pos.mpr ((prime_reciprocal hp).2.trans_lt (by norm_num))
  cases k with
  | modulus =>
    simp only [localWeight, seriesFactor, ← mul_sum, column_sum, mul_one]
  | shift =>
    simp only [localWeight, seriesFactor]
    rw [binary_expectation _ _ _ (column_sum _ _), zero_column p hc, hn,
      Nat.succ_sub_one, pow_succ, zero_mul, add_zero, goodWeight]
    field_simp
  | regular =>
    simp only [localWeight, seriesFactor]
    rw [binary_expectation _ _ _ (column_sum _ _), zero_column p hc, hn,
      Nat.succ_sub_one, pow_succ, goodWeight, unitWeight]
    generalize (1 - 1 / (p:ℝ)) ^ n = u
    field_simp
    ring

/-- Normalised law, with the entire exponent vector tilted jointly. -/
def tilted (k : Kind) (p C : ℕ) (y : ι → Fin (C+1)) : ℝ :=
  localWeight k p y * column p C y / seriesFactor k p (Fintype.card ι)

theorem tilted_nonneg (hp : Nat.Prime p) (k : Kind) (y : ι → Fin (C+1)) :
    0 ≤ tilted k p C y :=
  div_nonneg (mul_nonneg (localWeight_nonneg hp k y) (column_nonneg hp y))
    (seriesFactor_pos hp k _).le

theorem tilted_sum [Nonempty ι] (hp : Nat.Prime p) (hc : 0 < C) (k : Kind) :
    ∑ y : ι → Fin (C+1), tilted k p C y = 1 := by
  simp only [tilted, div_eq_mul_inv, ← sum_mul]
  rw [local_expectation hp hc k, mul_inv_cancel₀ (seriesFactor_pos hp k _).ne']

end BeyondBox.SiftTuples
