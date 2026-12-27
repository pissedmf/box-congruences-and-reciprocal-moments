module

public import BeyondBox.MarkedComparison.Weights
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A uniform estimate for the omitted Euler factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

def small (w : ℕ) := (Icc 1 w).filter Nat.Prime

theorem small_mem {q w : ℕ} : q ∈ small w ↔ q.Prime ∧ q ≤ w := by
  simp only [small, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.pos, h.2⟩, h.1⟩⟩

theorem small_mono : Monotone small := by
  intro a b h q hq
  obtain ⟨hp,ha⟩ := small_mem.mp hq
  exact small_mem.mpr ⟨hp, ha.trans h⟩

theorem small_prime {w : ℕ} : ∀ q ∈ small w, q.Prime :=
  fun _ hq => (small_mem.mp hq).1

private theorem factor_count {T : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hT : ∀ q ∈ T, q.Prime ∧ q ∣ n) :
    (T.card : ℝ) ≤ log n / log 2 := by
  have hd : modulus T ∣ n := by
    rw [← Int.natCast_dvd_natCast, modulus_dvd (fun q hq => (hT q hq).1)]
    exact fun q hq => Int.natCast_dvd_natCast.mpr (hT q hq).2
  have he : 2 ^ T.card ≤ n := by
    rw [← prod_const]
    exact (prod_le_prod₀ (fun _ _ => Nat.zero_le 2) (fun q hq => (hT q hq).1.two_le)).trans
      (Nat.le_of_dvd hn hd)
  rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), ← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast he)

private theorem reciprocal_diff {q : ℕ} (hq : 2 ≤ q) :
    density q ^ 2 ≤ 2 * (density q - (q : ℝ)⁻¹) := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : 0 < (q:ℝ) := by linarith
  have hu : 0 < (q:ℝ) - 1 := by linarith
  unfold density
  field_simp
  linarith

theorem reciprocal_sum {T : Finset ℕ} {w b : ℕ} (hw : 1 ≤ w) (hb : w ≤ b)
    (hT : T ⊆ Ioc w b) : ∑ q ∈ T, density q ^ 2 ≤ 2 * (w : ℝ)⁻¹ := by
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun q => density q ^ 2) hT
    (fun q _ _ => sq_nonneg _)
  refine hs.trans ?_
  calc
    _ ≤ ∑ q ∈ Ioc w b, 2 * (density q - (q : ℝ)⁻¹) := by
      exact sum_le_sum fun q hq => reciprocal_diff (by have := (mem_Ioc.mp hq).1; omega)
    _ ≤ _ := by
      rw [← mul_sum]
      suffices h : ∑ q ∈ Ioc w b, (density q - (q : ℝ)⁻¹) = (w : ℝ)⁻¹ - (b : ℝ)⁻¹ by
        rw [h]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)
      clear hs hT
      induction b, hb using Nat.le_induction with
      | base => simp
      | succ b h ih =>
        rw [sum_Ioc_succ_top h, ih, density]
        push_cast
        rw [add_sub_cancel_right]
        ring

/-- The total displacement from 1 of the factors above w. -/
def displacement (w n : ℕ) : ℝ := (log n / log 2 + 2) * (w : ℝ)⁻¹

theorem tail_sum {w b n : ℕ} (hw : 1 ≤ w) (hb : w ≤ b) (hn : 0 < n) :
    ∑ q ∈ small b \ small w, |localWeight q n - 1| ≤ displacement w n := by
  let T := small b \ small w
  have hs : T ⊆ Ioc w b := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_sdiff.mp hq
    obtain ⟨hp,hb'⟩ := small_mem.mp h
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun he => h' (small_mem.mpr ⟨hp,he⟩), hb'⟩
  let U := T.filter fun q => q ∣ n
  have hu : (U.card : ℝ) ≤ log n / log 2 :=
    factor_count hn fun q hq => ⟨small_prime q (mem_sdiff.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
  calc
    _ ≤ ∑ q ∈ T, ((if q ∣ n then (w : ℝ)⁻¹ else 0) + density q ^ 2) := by
      refine sum_le_sum fun q hq => ?_
      have hl : (w : ℝ) + 1 ≤ q := by exact_mod_cast (mem_Ioc.mp (hs hq)).1
      have hw' : (0:ℝ) < w := by exact_mod_cast hw
      have hq' : 0 < (q:ℝ) - 1 := by linarith
      by_cases hd : q ∣ n
      · rw [localWeight, ite_eq_left hd, ite_eq_left hd, show (q : ℝ) / (q - 1 : ℝ) - 1 =
            ((q : ℝ) - 1)⁻¹ by field_simp; ring, abs_of_nonneg (by positivity)]
        exact ((inv_le_inv₀ hq' hw').mpr (by linarith)).trans (le_add_of_nonneg_right (sq_nonneg _))
      · simp [hd, localWeight]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, displacement, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hu (by positivity)) (reciprocal_sum hw hb hs)

end BeyondBox.MarkedComparison
