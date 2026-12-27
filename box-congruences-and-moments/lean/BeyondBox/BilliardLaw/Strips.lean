module

public import BeyondBox.BilliardLaw.Charge
public import BeyondBox.BilliardLaw.Gauge
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Summing the measures of near-rational strips
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open scoped ENNReal

def strip (n m : ℕ) (ε : ℝ) : Set ℝ :=
  Set.Icc (((m : ℝ) - ε) / n) (((m : ℝ) + ε) / n)

theorem mem_strip {n m : ℕ} {ε α : ℝ} (hn : 0 < n) :
    α ∈ strip n m ε ↔ |α * n - m| ≤ ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [strip, Set.mem_Icc, div_le_iff₀ hn', le_div_iff₀ hn', abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem strip_bound {n m : ℕ} {ε b : ℝ} (hn : 0 < n) (hm : 0 < m)
    (he : 0 ≤ ε) (hb : 0 < b) (h : (m : ℝ) ≤ b * n) :
    volume.real (strip n m ε) ≤ 2 * ε * √b * charge n * charge m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk := sqrt_le_sqrt h
  rw [sqrt_mul hb.le] at hk
  have hl : √(n : ℝ) * √m ≤ √b * n := by
    refine (mul_le_mul_of_nonneg_left hk (sqrt_nonneg _)).trans ?_
    rw [mul_left_comm, ← sq, sq_sqrt hn'.le]
  rw [strip, volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) hn'.le),
    ← sub_div, show (m : ℝ) + ε - (m - ε) = 2 * ε by ring, charge, charge]
  have h₁ := sqrt_pos_of_pos hn'
  have h₂ := sqrt_pos_of_pos hm'
  field_simp
  linarith [mul_le_mul_of_nonneg_left hl he]

def bad (U ε b : ℝ) : Set ℝ :=
  ⋃ n ∈ productTable U, ⋃ m ∈ (productTable U).filter (fun m : ℕ => (m : ℝ) ≤ b * n), strip n m ε

theorem compact_bad (U ε b : ℝ) : IsCompact (bad U ε b) :=
  (productTable U).isCompact_biUnion fun _ _ => Finset.isCompact_biUnion _ fun _ _ => isCompact_Icc

theorem measure_bad {U ε b : ℝ} (he : 0 ≤ ε) (hb : 0 < b) :
    volume.real (bad U ε b) ≤
      2 * ε * √b * (∑ n ∈ productTable U, charge n) ^ 2 := by
  let F := productTable U
  rw [bad, sq, sum_mul_sum]
  simp only [mul_sum]
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun n hn => ?_)
  have hnonneg (m : ℕ) : 0 ≤ 2 * ε * √b * (charge n * charge m) :=
    mul_nonneg (by positivity) (mul_nonneg (charge_nonneg _) (charge_nonneg _))
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun m : ℕ => (m : ℝ) ≤ b * n) F) (fun m _ _ => hnonneg m))
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm,h⟩ := mem_filter.mp hm
  rw [← mul_assoc _ (charge n)]
  exact strip_bound (product_pos hn) (product_pos hm) he hb h

open MeasureTheory
open scoped ENNReal

def badScale (ψ : ℕ → ℝ) (M b : ℝ) (i : ℕ) : Set ℝ :=
  bad (M * √(X i)) (ψ (2 ^ i) / X i) b

theorem sum_bad (hF : FordUpper) {ψ : ℕ → ℝ} (hψ : Gauge ψ) (hs : Summable (dyadicTerm ψ))
    {M b : ℝ} (hM : 1 ≤ M) (hb : 0 < b) :
    Summable (fun i => volume.real (badScale ψ M b i)) := by
  obtain ⟨L,hL,h⟩ := product_charge hF
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  rw [← summable_nat_add_iff N]
  have hs' := (summable_nat_add_iff N).mpr (hs.mul_left (2 * √b * (L * M) ^ 2))
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ hs'
  intro n
  let i := n + N
  have hx := X_pos i
  have hp := hψ.dyadic_pos i
  have h₁ := hN i (Nat.le_add_left _ _) M hM
  have he := div_pos hp hx
  refine (measure_bad he.le hb).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun n _ => charge_nonneg n) h₁ 2) (by positivity)).trans ?_)
  change 2 * (ψ (2 ^ i) / X i) * √b * (L * (M * √(X i)) * density i) ^ 2 ≤
    2 * √b * (L * M) ^ 2 * dyadicTerm ψ i
  rw [dyadicTerm, mul_pow, mul_pow L, mul_pow M, sq_sqrt hx.le]
  exact le_of_eq (by field_simp)

theorem ae_bad_finite (hF : FordUpper) {ψ : ℕ → ℝ} (hψ : Gauge ψ)
    (hs : Summable (dyadicTerm ψ)) {M b : ℝ} (hM : 1 ≤ M) (hb : 0 < b) :
    ∀ᵐ α : ℝ, ∀ᶠ i in atTop, α ∉ badScale ψ M b i := by
  have h := (sum_bad hF hψ hs hM hb).tsum_ofReal_ne_top
  have hf (i : ℕ) : volume (badScale ψ M b i) ≠ ∞ := (compact_bad _ _ _).measure_lt_top.ne
  simp only [measureReal_def, ENNReal.ofReal_toReal (hf _)] at h
  exact ae_eventually_notMem h

end BeyondBox.BilliardLaw
