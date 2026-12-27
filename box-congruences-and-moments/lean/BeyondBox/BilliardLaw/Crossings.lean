module

public import BeyondBox.BilliardLaw.Strips
public import BeyondBox.DoublePell.Spectrum

/-!
# A small spectral gap produces two products
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open BeyondBox.DoublePell

theorem nat_sq_gap {u v : ℕ} (h : u < v) : (1 : ℝ) ≤ (v : ℝ) ^ 2 - (u : ℝ) ^ 2 := by
  have hv : (u : ℝ) + 1 ≤ v := by exact_mod_cast h
  nlinarith [Nat.cast_nonneg (α := ℝ) u]

theorem square_product {U : ℝ} {u v : ℕ} (h : u < v)
    (hu : (u : ℝ) ≤ U) (hv : (v : ℝ) ≤ U) :
    ∃ n ∈ productTable (2 * U), (n : ℝ) = (v : ℝ) ^ 2 - (u : ℝ) ^ 2 := by
  refine ⟨(v-u)*(v+u), product_mem (by omega) (by omega) ?_ ?_, ?_⟩
  · rw [Nat.cast_sub h.le]
    linarith [Nat.cast_nonneg (α := ℝ) u]
  · rw [Nat.cast_add]
    linarith
  · rw [Nat.cast_mul, Nat.cast_sub h.le, Nat.cast_add]
    ring

private theorem crossed {α ε U : ℝ} {m n r s : ℕ}
    (hα : 0 < α) (he : ε < α) (hrm : r < m)
    (hm : (m : ℝ) ≤ U) (hn : (n : ℝ) ≤ U) (hr : (r : ℝ) ≤ U) (hs : (s : ℝ) ≤ U)
    (h : |level α m n - level α r s| ≤ ε) :
    ∃ u ∈ productTable (2 * U), ∃ v ∈ productTable (2 * U), |α * u - v| ≤ ε := by
  have hns : n < s := by
    by_contra! hsn
    have hq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_le.mpr hsn) 2
    have hx := mul_le_mul_of_nonneg_left (nat_sq_gap hrm) hα.le
    have h' := (le_abs_self _).trans h
    unfold level at h'
    linarith
  obtain ⟨u,hu,hu'⟩ := square_product hrm hr hm
  obtain ⟨v,hv,hv'⟩ := square_product hns hn hs
  refine ⟨u,hu,v,hv,?_⟩
  rw [hu',hv',show α * ((m : ℝ) ^ 2 - (r : ℝ) ^ 2) - ((s : ℝ) ^ 2 - (n : ℝ) ^ 2) =
    level α m n - level α r s by unfold level; ring]
  exact h

theorem approximate {α ε U : ℝ} {m n r s : ℕ}
    (hα : 0 < α) (he : ε < α) (he' : ε < 1)
    (hm : (m : ℝ) ≤ U) (hn : (n : ℝ) ≤ U) (hr : (r : ℝ) ≤ U) (hs : (s : ℝ) ≤ U)
    (hne : (m,n) ≠ (r,s)) (h : |level α m n - level α r s| ≤ ε) :
    ∃ u ∈ productTable (2 * U), ∃ v ∈ productTable (2 * U), |α * u - v| ≤ ε := by
  rcases lt_trichotomy r m with h₁|rfl|h₂
  · exact crossed hα he h₁ hm hn hr hs h
  · unfold level at h
    have h' := abs_le.mp h
    rcases lt_trichotomy n s with hns|rfl|hsn
    · linarith [nat_sq_gap hns]
    · exact (hne rfl).elim
    · linarith [nat_sq_gap hsn]
  · rw [abs_sub_comm] at h
    exact crossed hα he h₂ hr hs hm hn h

end BeyondBox.BilliardLaw
