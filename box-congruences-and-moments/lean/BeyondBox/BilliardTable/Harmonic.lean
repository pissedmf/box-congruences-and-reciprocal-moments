module

public import BeyondBox.BilliardLaw.Comparison
public import BeyondBox.Pairs.PrimeBins

/-!
# Prime windows from the existing quantitative Mertens input
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem mass_estimate (mt : Mertens) {U V : ℝ} (hu : 20 ≤ U) (hv : U ≤ V) :
    |mass (segment U V) - (log V - log U)| ≤ 2 / U ^ 2 := by
  have h := (accuracy mt hu hv).estimate U ⟨le_rfl, hv⟩
  rwa [PrimeSum.tail, filter_true_of_mem (fun p hp => (mem_segment.mp hp).2.1)] at h

theorem mass_atom {U V : ℝ} (hu : 0 < U) {p : ℕ} (hp : p ∈ segment U V) :
    (p : ℝ)⁻¹ ≤ 2 / U ^ 2 := by
  obtain ⟨h, hl, _⟩ := mem_segment.mp hp
  have h' : 0 < (p : ℝ) := by exact_mod_cast h.pos
  rw [← one_div, div_le_div_iff₀ h' (by positivity)]
  nlinarith [quadratic_le_exp_of_nonneg hu.le, (le_log_iff_exp_le h').mp hl]

theorem mass_remove {U V : ℝ} (hu : 0 < U) (F : Finset ℕ) :
    mass (segment U V) - F.card * (2 / U ^ 2) ≤ mass (segment U V \ F) := by
  let P := segment U V
  have he : segment U V \ F = P \ (P ∩ F) := by ext; simp [P]
  have hi : mass (P ∩ F) ≤ F.card * (2 / U ^ 2) := by
    refine (sum_le_card_nsmul _ _ _ (fun p hp => mass_atom hu (mem_inter.mp hp).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right)
      (by positivity)
  rw [he]
  unfold mass at *
  rw [sum_sdiff_eq_sub inter_subset_left]
  exact sub_le_sub_left hi _

/-- A multiplicative interval shorter than the factor 1.1 used in B10. -/
def window (y : ℝ) : Finset ℕ := segment (log y) (log y + 1 / 20)

theorem mem_window {y : ℝ} (hy : 0 < y) {p : ℕ} (hp : p ∈ window y) :
    Nat.Prime p ∧ y ≤ p ∧ (p : ℝ) ≤ 11 / 10 * y := by
  obtain ⟨h, hl, hh⟩ := mem_segment.mp hp
  have h' : 0 < (p : ℝ) := by exact_mod_cast h.pos
  refine ⟨h, (log_le_log_iff hy h').mp hl, ?_⟩
  have he : exp (1 / 20) ≤ 11 / 10 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  apply ((log_lt_iff_lt_exp h').mp hh).le.trans
  rw [exp_add, exp_log hy, mul_comm]
  exact mul_le_mul_of_nonneg_right he hy.le

theorem window_mass (mt : Mertens) {y : ℝ} (hy : 1000 ≤ log y)
    {F : Finset ℕ} (hF : F.card ≤ 3) :
    1 / (100 * log y) ≤ mass (window y \ F) := by
  let U := log y
  have hu : 1000 ≤ U := hy
  have h : 0 < U := by linarith
  have hv : 0 < U + 1 / 20 := by positivity
  have hlog := one_sub_inv_le_log_of_pos (div_pos hv h)
  rw [log_div hv.ne' h.ne', inv_div] at hlog
  have hs := (abs_le.mp (mass_estimate mt (show 20 ≤ U by linarith)
    (show U ≤ U + 1 / 20 by linarith))).1
  refine le_trans ?_ (mass_remove h F)
  have hc : (F.card : ℝ) ≤ 3 := by exact_mod_cast hF
  have he : 1 / (100 * U) + 4 * (2 / U ^ 2) ≤ 1 - U / (U + 1 / 20) := by
    field_simp
    nlinarith
  change 1 / (100 * U) ≤ mass (segment U (U + 1 / 20)) - _
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 / U ^ 2 by positivity)]

theorem window_count (mt : Mertens) {y L : ℝ} (hy : 0 < y) (hu : 1000 ≤ log y)
    (hl : log y ≤ L) {F : Finset ℕ} (hF : F.card ≤ 3) :
    y / (100 * L) ≤ ((window y \ F).card : ℝ) := by
  have he := window_mass mt hu hF
  have hh : mass (window y \ F) ≤ (window y \ F).card * y⁻¹ := by
    refine (sum_le_card_nsmul _ _ _ (fun p hp => ?_)).trans (nsmul_eq_mul _ _).le
    exact inv_anti₀ hy (mem_window hy (mem_sdiff.mp hp).1).2.1
  have hb : 1 / (100 * L) ≤ mass (window y \ F) :=
    (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)).trans he
  rw [← div_eq_mul_inv] at hh
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using (le_div_iff₀ hy).mp (hb.trans hh)

end BeyondBox.BilliardTable
