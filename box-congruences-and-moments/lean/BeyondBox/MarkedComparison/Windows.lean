module

public import BeyondBox.MarkedComparison.Rounded

/-!
# Exact interval separation by prime phases
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι : Type*} [Fintype ι]

/-- One phase for each prime. The map does not depend on the cell. -/
def phase (k X j p : ℕ) : ℂ := ((root (period k X) ^ j)⁻¹) ^ digit k X p

@[simp] theorem phase_norm (k X j p : ℕ) : ‖phase k X j p‖ = 1 := by
  rw [phase, norm_pow, norm_inv, norm_root_pow, inv_one, one_pow]

def coeff (k X b j : ℕ) := prefixCoeff (period k X) (cutoff k X b) j

theorem cutoff_inversion {p : ι → ℕ} {X b : ℕ} (hp : ∀ i, 0 < p i)
    (hX : ∏ i, p i ≤ X) (hb : b ≤ X) :
    ∑ j ∈ range (period (Fintype.card ι) X),
      coeff (Fintype.card ι) X b j * ∏ i, phase (Fintype.card ι) X j (p i) =
      if ∏ i, p i ≤ b then (1 : ℂ) else 0 := by
  have hc := ((code_lt_cutoff hp hX).mpr hX).trans_le (cutoff_le (le_refl X))
  simp only [coeff, phase, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i, digit (Fintype.card ι) X (p i) = code X p from rfl,
    prefix_inversion hc (cutoff_le hb)]
  simp only [code_lt_cutoff hp hX]

def cell (A : Finset (ι → ℕ)) (a b : ℕ) :=
  A.filter fun p => a < ∏ i, p i ∧ ∏ i, p i ≤ b

theorem cell_sum {A : Finset (ι → ℕ)} {X a b : ℕ} (D : (ι → ℕ) → ℝ)
    (hp : ∀ p ∈ A, ∀ i, 0 < p i) (hX : ∀ p ∈ A, ∏ i, p i ≤ X)
    (ha : a ≤ b) (hb : b ≤ X) :
    ((∑ p ∈ cell A a b, D p : ℝ) : ℂ) =
      ∑ j ∈ range (period (Fintype.card ι) X),
        (coeff (Fintype.card ι) X b j - coeff (Fintype.card ι) X a j) *
          ∑ p ∈ A, (∏ i, phase (Fintype.card ι) X j (p i)) * D p := by
  simp only [cell, sum_filter, mul_sum]
  push_cast
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun p h => ?_
  simp only [← mul_assoc, sub_mul, sum_sub_distrib, ← sum_mul]
  rw [cutoff_inversion (hp p h) (hX p h) hb, cutoff_inversion (hp p h) (hX p h) (ha.trans hb)]
  split_ifs <;> first | omega | norm_num

/-- The inner sum permitted by the Hughes estimate. -/
def twist (A : Finset (ι → ℕ)) (D : (ι → ℕ) → ℝ) (ξ : ℕ → ℂ) : ℂ :=
  ∑ p ∈ A, (∏ i, ξ (p i)) * (D p : ℂ)

theorem cell_bound {A : Finset (ι → ℕ)} {X a b : ℕ} (D : (ι → ℕ) → ℝ)
    (hp : ∀ p ∈ A, ∀ i, 0 < p i) (hX : ∀ p ∈ A, ∏ i, p i ≤ X)
    (ha : a ≤ b) (hb : b ≤ X) :
    |∑ p ∈ cell A a b, D p| ≤
      ∑ j ∈ range (period (Fintype.card ι) X),
        2 * envelope (period (Fintype.card ι) X) j *
          ‖twist A D (phase (Fintype.card ι) X j)‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, cell_sum D hp hX ha hb]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul, two_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add
    (prefixCoeff_le (mem_range.mp hj) (cutoff_le hb))
    (prefixCoeff_le (mem_range.mp hj) (cutoff_le (ha.trans hb))))

theorem twist_le (A : Finset (ι → ℕ)) (D : (ι → ℕ) → ℝ) {ξ : ℕ → ℂ}
    (hξ : ∀ p, ‖ξ p‖ ≤ 1) : ‖twist A D ξ‖ ≤ ∑ p ∈ A, |D p| := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hξ (p i)))

end BeyondBox.MarkedComparison
