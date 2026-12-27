module

public import BeyondBox.FieldProducts.Scales
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.NormNum

/-!
# Regular index versus permutation index in the varying orbit
-/

@[expose] public section

noncomputable section

open Equiv Equiv.Perm Finset Real
open scoped Classical

namespace BeyondBox.FieldProducts

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Sum of cycle lengths minus one per cycle, omitting fixed points. -/
def permIndex (σ : Perm α) : ℕ := σ.cycleType.sum - σ.cycleType.card

private theorem cycle_count (s : Multiset ℕ) (h : ∀ j ∈ s, 2 ≤ j) :
    2 * s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs := ih fun j hj ↦ h j (Multiset.mem_cons_of_mem hj)
    rw [Multiset.card_cons, Multiset.sum_cons]
    omega

theorem index_one_is_swap {σ : Perm α} (h : permIndex σ = 1) : σ.IsSwap := by
  have h₂ := cycle_count σ.cycleType (fun _ hj ↦ two_le_of_mem_cycleType hj)
  unfold permIndex at h
  have h₀ : σ.cycleType.card ≠ 0 := by
    intro he
    rw [card_cycleType_eq_zero.mp he, cycleType_one] at h
    simp at h
  have hc : σ.cycleType.card = 1 := by omega
  have hs : σ.cycleType.sum = 2 := by omega
  obtain ⟨n, he⟩ := Multiset.card_eq_one.mp hc
  rw [he, Multiset.sum_singleton] at hs
  exact isSwap_iff_cycleType.mpr (by rw [he, hs])

/-- The regular index is at most m/2 times the index on the embeddings
whenever the inertia action on those embeddings preserves the order. -/
theorem index_comparison (σ : Perm α) {m : ℝ} (hm : 0 ≤ m) :
    m * (1 - 1 / (orderOf σ : ℝ)) ≤ (permIndex σ : ℝ) * (m / 2) := by
  by_cases he : σ = 1
  · subst σ
    simp [permIndex, cycleType_one]
  have h₂ := cycle_count σ.cycleType (fun _ hj ↦ two_le_of_mem_cycleType hj)
  have hc := card_cycleType_pos.mpr he
  have hpos : 1 ≤ permIndex σ := by unfold permIndex; omega
  rcases hpos.eq_or_lt with h | h
  · rw [(index_one_is_swap h.symm).orderOf, ← h]
    push_cast
    linarith
  · have hge : (2 : ℝ) ≤ permIndex σ := by exact_mod_cast (show 2 ≤ permIndex σ by omega)
    have ho : 0 ≤ (1 : ℝ) / orderOf σ := by positivity
    nlinarith [mul_nonneg hm ho, mul_le_mul_of_nonneg_right hge hm]

/-- Multiplication over the good primes. The omitted primes are accounted
for by a constant independent of the varying polynomial. -/
theorem regular_product {m : ℝ} (hm : 0 ≤ m) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 1 ≤ p) (σ : ℕ → Perm α) :
    (∏ p ∈ s, (p : ℝ) ^ (m * (1 - 1 / (orderOf (σ p) : ℝ)))) ≤
      (∏ p ∈ s, (p : ℝ) ^ permIndex (σ p)) ^ (m / 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    rw [prod_insert h, prod_insert h, mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul ?_ (ih (fun q hq ↦ hp q (mem_insert_of_mem hq))) (by positivity)
      (by positivity)
    rw [← rpow_natCast_mul (Nat.cast_nonneg p)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hp p (mem_insert_self _ _))
      (index_comparison (σ p) hm)

end BeyondBox.FieldProducts
