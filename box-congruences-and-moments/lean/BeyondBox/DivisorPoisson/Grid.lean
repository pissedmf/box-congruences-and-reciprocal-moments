module

public import BeyondBox.DivisorPoisson.Divisors
public import BeyondBox.DivisorPoisson.Kernel

/-!
# Discretization of all translates in a frequency band
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open DivisorProfile MeasureTheory

def gridSize (k : ℕ) : ℕ := 2 * (2^k)^4 + 1

def grid (k i : ℕ) : ℝ := i / ((2:ℝ)^k)^3 - 2^k

theorem grid_mesh (k : ℕ) (x : ℝ) (hx : |x| ≤ 2^k) :
    ∃ i ∈ range (gridSize k), |x - grid k i| ≤ (((2:ℝ)^k)^3)⁻¹ := by
  let R := (2:ℝ)^k
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR3 : 0 < R^3 := by positivity
  let z := (x+R) * R^3
  have hz : 0 ≤ z := mul_nonneg (by linarith [(abs_le.mp hx).1]) hR3.le
  have hi := Nat.floor_le hz
  refine ⟨⌊z⌋₊, mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
  · have hu : z ≤ 2 * R^4 := by
      calc
        _ ≤ (R + R) * R^3 := by
          unfold z
          gcongr
          exact (abs_le.mp hx).2
        _ = _ := by ring
    have hu' : (⌊z⌋₊:ℝ) ≤ 2 * ((2:ℝ)^k)^4 := hi.trans hu
    exact_mod_cast hu'
  · have he : x - grid k ⌊z⌋₊ = (z-⌊z⌋₊) / R^3 := by
      change x - ((⌊z⌋₊:ℝ) / R^3 - R) = _
      rw [eq_div_iff hR3.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hR3.ne']
      dsimp [z]
      ring
    rw [he, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hi) hR3.le)]
    exact (div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one z] :
      z-⌊z⌋₊ ≤ 1) hR3.le).trans (one_div _).le

theorem grid_card (k : ℕ) : (gridSize k : ℝ) ≤ 3 * ((2:ℝ)^k)^4 := by
  unfold gridSize
  push_cast
  linarith [one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)) (n := 4)]

def margin (m : ℕ) : ℝ := Real.exp (-Real.log 2 / m)

theorem margin_pos (m : ℕ) : 0 < margin m := Real.exp_pos _

theorem margin_lt {m : ℕ} (hm : 0 < m) : margin m < 1 := by
  rw [margin, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos (by norm_num))) (by positivity)

theorem margin_pow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (margin m ^ k)^m = ((2:ℝ)^k)⁻¹ := by
  have h : margin m ^ m = (2:ℝ)⁻¹ := by
    rw [margin, ← Real.exp_natCast_mul, mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),
      Real.exp_neg, Real.exp_log (by norm_num)]
  rw [← pow_mul, mul_comm k, pow_mul, h, inv_pow]

theorem margin_ge {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ((2:ℝ)^k)⁻¹ ≤ margin m ^ k := by
  rw [← margin_pow hm]
  simpa using pow_le_pow_of_le_one (pow_nonneg (margin_pos m).le k)
    (pow_le_one₀ (margin_pos m).le (margin_lt hm).le) hm

def gridBound (m k : ℕ) : ℝ := (9 + 16 * Real.pi) * margin m ^ k

theorem grid_sup {m k : ℕ} (hm : 0 < m) {F : ℝ → ℂ} {S : ℝ} (hF : Shift S F)
    (hS : S ≤ 2^k / 2) (h : ∀ i ∈ range (gridSize k), ‖band k F (grid k i)‖ ≤ margin m ^ k) :
    bandNorm k F ≤ gridBound m k := by
  let R := (2:ℝ)^k
  have hR : 0 < R := by unfold R; positivity
  have hm' : 0 < margin m ^ k := pow_pos (margin_pos m) _
  have hu : R⁻¹ ≤ margin m ^ k := margin_ge hm _
  apply ciSup_le
  intro x
  by_cases hx : |x| ≤ R
  · obtain ⟨i, hi, hi'⟩ := grid_mesh _ _ hx
    have he := norm_band_move k hF.cont hF.bounded x (grid k i)
    refine (norm_le_norm_sub_add _ _).trans
      ((add_le_add (he.trans (mul_le_mul_of_nonneg_left hi' (by positivity))) (h i hi)).trans ?_)
    change 16 * Real.pi * R^2 * (R^3)⁻¹ + _ ≤ _
    rw [show 16 * Real.pi * R^2 * (R^3)⁻¹ = 16 * Real.pi * R⁻¹ by field_simp]
    unfold gridBound
    nlinarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  · have hy (y : ℝ) (hy : |y| ≤ S) : R / 2 ≤ |x-y| := by
      change S ≤ R / 2 at hS
      linarith [show R < |x| from lt_of_not_ge hx, abs_sub_abs_le_abs_sub x y]
    have hh := hF.move k (fun _ => 1) x (gridBound m k) continuous_const (by
      intro y hy'
      have hyx : 0 < |x-y| := lt_of_lt_of_le (by positivity) (hy y hy')
      refine (norm_band_one k (abs_pos.mp hyx)).trans ((div_le_div_of_nonneg_left
        (by norm_num) (by positivity) (hy y hy')).trans ?_)
      rw [show 4 / (R / 2) = 8 * R⁻¹ by ring]
      unfold gridBound
      nlinarith [mul_nonneg Real.pi_pos.le hm'.le])
    simpa using hh

end BeyondBox.DivisorPoisson
