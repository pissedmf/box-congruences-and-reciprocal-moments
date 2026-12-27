module

public import BeyondBox.CrossModuli.Hits

/-!
# Costs of a common prime and of the reciprocal-prime restriction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossModuli

open scoped Topology


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ones (r : ι → ℕ → ℕ) (p : ℕ) (x : ι → ℕ) :=
  ∑ i, penalty r p {i} x

def pairs (r : ι → ℕ → ℕ) (p : ℕ) (x : ι → ℕ) :=
  ∑ i, ∑ j, if i = j then 0 else penalty r p {i,j} x

def cost (r : ι → ℕ → ℕ) (p : ℕ) (x : ι → ℕ) :=
  pairs r p x + 100 * (p:ℝ)⁻¹ * ones r p x

theorem ones_nonneg (r : ι → ℕ → ℕ) (p : ℕ) (x : ι → ℕ) :
    0 ≤ ones r p x := sum_nonneg fun _ _ => penalty_nonneg ..

theorem pairs_nonneg (r : ι → ℕ → ℕ) (p : ℕ) (x : ι → ℕ) :
    0 ≤ pairs r p x := by
  apply sum_nonneg
  intro i _
  exact sum_nonneg fun j _ => by split <;> simp [penalty_nonneg]

theorem cost_nonneg (r : ι → ℕ → ℕ) (p : ℕ) (x : ι → ℕ) :
    0 ≤ cost r p x := add_nonneg (pairs_nonneg ..) (mul_nonneg (by positivity) (ones_nonneg ..))

variable {r : ι → ℕ → ℕ} {L p : ℕ} {T : ι → ℝ} (F : Family r L)
  (ht : ∀ i, F.M ≤ T i) (hn : Fintype.card ι ≤ 4) (hp : p.Prime) (hL : L < p)

omit [DecidableEq ι] in
private theorem count_four (hn : Fintype.card ι ≤ 4) {f : ι → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i, f i ≤ M) : ∑ i, f i ≤ 4 * M := by
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hm

include ht hn hp hL in
theorem Family.ones_bound :
    (∑ x ∈ cart L T, ones r p x) ≤ 4 * (F.R p * boxMass r L T) := by
  rw [show (∑ x ∈ cart L T, ones r p x) = ∑ i, ∑ x ∈ cart L T, penalty r p {i} x
    from sum_comm]
  apply count_four hn (mul_nonneg (F.budget.nonneg _) (box_nonneg ..))
  intro i
  simpa using F.sum_penalty ht hp hL {i}

include ht hn hp hL in
theorem Family.pairs_bound :
    (∑ x ∈ cart L T, pairs r p x) ≤ 4 * (4 * ((F.R p)^2 * boxMass r L T)) := by
  unfold pairs
  rw [sum_comm]
  have hb := mul_nonneg (sq_nonneg (F.R p)) (box_nonneg r L T)
  apply count_four hn (mul_nonneg (by norm_num) hb)
  intro i
  rw [sum_comm]
  apply count_four hn hb
  intro j
  by_cases h : i = j
  · simp only [h,↓reduceIte,sum_const_zero]
    exact hb
  · simp only [h,↓reduceIte]
    simpa [h] using F.sum_penalty ht hp hL {i,j}

include ht hn hp hL in
theorem Family.cost_bound :
    (∑ x ∈ cart L T, cost r p x) ≤ 416 * (F.R p)^2 * boxMass r L T := by
  unfold cost
  rw [sum_add_distrib,← mul_sum]
  have h₀ := sum_nonneg (s:=cart L T) (fun x _ => ones_nonneg r p x)
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left (F.budget.inv p)
    (by norm_num : (0:ℝ) ≤ 100)) (F.ones_bound ht hn hp hL) h₀
    (mul_nonneg (by norm_num) (F.budget.nonneg _))
  refine (add_le_add (F.pairs_bound ht hn hp hL) hu).trans_eq ?_
  ring

end BeyondBox.CrossModuli
