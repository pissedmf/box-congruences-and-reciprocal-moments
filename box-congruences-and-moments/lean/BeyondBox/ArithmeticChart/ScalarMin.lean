module

public import BeyondBox.Sparse.Scalar

/-!
# The exact scalar optimum for a separate product
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.ArithmeticChart


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- The scalar objective is bounded below both by one and by the volume
divided by the prime. The full monomial enforces the second bound. -/
theorem product_cost_lower {H θ : ι → ℝ} (hH : ∀ i, 1 ≤ H i)
    (hθ : Admissible (Grid.rect fun _ => 1) θ) :
    max 1 (vol H univ / p) ≤ ∏ i, max 1 (H i / (p:ℝ)^θ i) := by
  have hp := prime_one p
  have h₀ := zero_lt_one.trans hp
  have hs : ∑ i, θ i ≤ 1 := by
    simpa only [Nat.cast_one,one_mul] using hθ.2 (fun _ => 1)
      (Grid.mem_rect.mpr fun _ => le_rfl)
  apply max_le (one_le_prod₀ fun _ _ => le_max_left _ _)
  have h : (p:ℝ)^(∑ i, θ i) ≤ p := by
    exact (Real.rpow_le_rpow_of_exponent_le hp.le hs).trans_eq (Real.rpow_one _)
  have hH' (i : ι) : 0 ≤ H i := zero_le_one.trans (hH i)
  refine (div_le_div_of_nonneg_left (prod_nonneg fun i _ => hH' i) (by positivity) h).trans ?_
  rw [Real.rpow_sum_of_pos h₀,← prod_div_distrib]
  exact prod_le_prod₀ (fun i _ => div_nonneg (hH' i) (by positivity)) (fun _ _ => le_max_right _ _)

/-- A minimizing weight exists with this exact value. -/
theorem product_cost_optimal (p : ℕ) [Fact p.Prime] {H : ι → ℝ} (hH : ∀ i, 1 ≤ H i) :
    ∃ θ, Admissible (Grid.rect fun _ => 1) θ ∧
      (∏ i, max 1 (H i / (p:ℝ)^θ i)) = max 1 (vol H univ / p) := by
  obtain ⟨L,hL,hopt⟩ := allocate_lcm hH (fun _ => NeZero.pos p)
  have hf : Path.Fits (Grid.rect fun _ => 1) L p := by
    apply Grid.rect_fits hL.lower
    rw [budget_one]
    rcases (univ : Finset ι).eq_empty_or_nonempty with h₀ | hu
    · rw [h₀,vol,prod_empty]
      exact (prime_one p).le
    have h := hL.subset univ
    rwa [joint_const _ hu] at h
  refine ⟨_,weights L hL.lower hf,?_⟩
  rw [scale_const hH (NeZero.pos p)] at hopt
  refine Eq.trans (prod_congr rfl ?_) hopt
  intro i _
  have hp := prime_one p
  have hi := zero_lt_one.trans_le (hL.lower i)
  rw [Real.rpow_logb (zero_lt_one.trans hp) hp.ne' hi,max_eq_right ((one_le_div hi).mpr (hL.upper i))]

end BeyondBox.ArithmeticChart
