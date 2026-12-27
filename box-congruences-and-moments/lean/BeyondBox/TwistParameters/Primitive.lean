module

public import BeyondBox.TwistParameters.Data
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Primitive lattice discrepancy by content inversion
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Tile

variable {R : Tile} {P C : ℝ}

/-- A zero vector would violate the positive content assumption. -/
lemma Regular.primitive_eq (h : R.Regular P C) :
    R.primitive = ∑ d ∈ Icc 1 ⌊P⌋₊, mob d * R.multiples d := by
  unfold primitive multiples
  simp only [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  have hvp := h.nonzero v hv
  have hf : (Icc 1 ⌊P⌋₊).filter (fun d => d ∣ R.content v) = (R.content v).divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    refine ⟨fun hh => ⟨hh.2, hvp.ne'⟩, fun hh => ⟨⟨?_, ?_⟩, hh.1⟩⟩
    · exact Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hh)
    · exact (Nat.le_of_dvd hvp hh.1).trans (Nat.le_floor (h.bounded v hv))
  rw [← sum_filter, hf, mob_sum]

lemma expected_abs (R : Tile) (d : ℕ) :
    |mob d * R.expected d| ≤ |R.area| / (d : ℝ)^2 := by
  rw [abs_mul, expected]
  apply (mul_le_of_le_one_left (abs_nonneg _) (mob_abs _)).trans
  split
  · rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
  · rw [abs_zero]
    positivity

lemma summable (R : Tile) : Summable fun d => mob d * R.expected d := by
  have h := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).mul_left |R.area|
  exact Summable.of_norm_bounded h fun d => by
    simpa only [Real.norm_eq_abs, div_eq_mul_inv] using expected_abs R d

lemma main_eq (R : Tile) (n : ℕ) :
    R.main = (∑ d ∈ Icc 1 n, mob d * R.expected d) +
      ∑' d, mob (d + (n+1)) * R.expected (d + (n+1)) := by
  rw [main, ← R.summable.sum_add_tsum_nat_add (n+1)]
  have h0 : R.expected 0 = 0 := by simp [expected]
  rw [sum_range_succ', h0, mul_zero, add_zero, range_eq_Ico,
    sum_Ico_add' (fun d => mob d * R.expected d) 0 n (c := 1), zero_add,
    Ico_add_one_right_eq_Icc]

/-- Summing the inverse squares by a telescoping majorant. -/
lemma tail (R : Tile) {n : ℕ} (hn : 0 < n) :
    |∑' d, mob (d + (n+1)) * R.expected (d + (n+1))| ≤ |R.area| / n := by
  have hs := (summable_nat_add_iff (n+1)).mpr R.summable
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat.abs
  refine Eventually.of_forall fun k => ?_
  let f (i : ℕ) := |R.area| / ((i : ℝ) + n)
  calc
    _ ≤ ∑ i ∈ range k, |mob (i + (n+1)) * R.expected (i + (n+1))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range k, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => (expected_abs _ _).trans ?_
      dsimp [f]
      push_cast
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      rw [show (i : ℝ) + (n + 1) = (i : ℝ) + n + 1 by ring,
        show (i : ℝ) + 1 + n = (i : ℝ) + n + 1 by ring]
      field_simp
      linarith [abs_nonneg R.area]
    _ ≤ |R.area| / n := by
      rw [sum_range_sub']
      exact (sub_le_self (f 0) (show 0 ≤ f k by unfold f; positivity)).trans_eq
        (by simp [f])

lemma Regular.head (h : R.Regular P C) (hP : 1 ≤ P) (hC : 0 ≤ C) :
    |R.primitive - (∑ d ∈ Icc 1 ⌊P⌋₊, mob d * R.expected d)| ≤
      2 * C * P * (1 + log P) := by
  have hh := harmonic_floor_le_one_add_log P hP
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have hp := zero_le_one.trans hP
  rw [h.primitive_eq, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*C*P by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd0, hd1⟩ := mem_Icc.mp hd
  have hr : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hu := (Nat.cast_le.mpr hd1).trans (Nat.floor_le hp)
  rw [← mul_sub, abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (mob_abs _)).trans
  apply (h.discrepancy d hd0 hu).trans
  have h1 := (one_le_div hr).mpr hu
  have h2 := mul_le_mul_of_nonneg_left h1 hC
  rw [div_eq_mul_inv] at h2 ⊢
  linarith

/-- The primitive estimate is uniform in the modulus. -/
theorem Regular.error (h : R.Regular P C) (hP : 1 ≤ P) (hC : 0 ≤ C) :
    |R.primitive - R.main| ≤ C * P * (4 + 2 * log P) := by
  have hn := Nat.floor_pos.mpr hP
  have hn' : 1 ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast hn
  have hp := zero_le_one.trans hP
  have hu : |R.area| / (⌊P⌋₊ : ℝ) ≤ 2*C*P := by
    rw [div_le_iff₀ (by linarith : 0 < (⌊P⌋₊ : ℝ))]
    have hu : P ≤ 2 * (⌊P⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one P]
    apply h.area_bound.trans
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ C * P by positivity)]
  rw [R.main_eq ⌊P⌋₊, ← sub_sub]
  apply (abs_sub _ _).trans
  apply (add_le_add (h.head hP hC) ((R.tail hn).trans hu)).trans_eq
  ring

end Tile

theorem Tiling.error {count area P C size : ℝ} (h : Tiling count area P C size)
    (hP : 1 ≤ P) (hC : 0 ≤ C) :
    |count - area| ≤ size * (C * P * (4 + 2 * log P)) := by
  obtain ⟨cells, tile, hc, ht, rfl, rfl⟩ := h
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ _ fun i hi => (ht i hi).error hP hC).trans ?_
  rw [nsmul_eq_mul]
  have hp := zero_le_one.trans hP
  have hl := log_nonneg hP
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- A convenient power envelope to use after summing over the two sieve indices. -/
lemma Tiling.power {count area P C size : ℝ} (h : Tiling count area P C size)
    (hP : 1 ≤ P) (hC : 0 ≤ C) (hs : 0 ≤ size) :
    |count - area| ≤ size * (8 * C * P ^ (3/2 : ℝ)) := by
  have hp := zero_le_one.trans hP
  apply (h.error hP hC).trans
  apply mul_le_mul_of_nonneg_left _ hs
  have hb : 4 + 2 * log P ≤ 8 * P ^ (1/2 : ℝ) := by
    linarith [Real.log_le_rpow_div hp (show 0 < (1/2 : ℝ) by norm_num),
      one_le_rpow hP (show 0 ≤ (1/2 : ℝ) by norm_num)]
  refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ C * P by positivity)).trans_eq ?_
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by linarith : 0 < P),
    Real.rpow_one]
  ring

end BeyondBox.TwistParameters
