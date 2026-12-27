module

public import BeyondBox.SiftTuples.Cover
public import BeyondBox.SiftTuples.Saving

/-!
# An interval equipped with all of its primary and reserve lists
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open scoped Function

/-- One factor, possibly the modulus. For the modulus every list is empty. -/
structure BandPlan (J ρ : Type*) [Fintype ρ] where
  a : ℕ
  b : ℕ
  j : ℕ
  extra : Finset ℕ
  B : J → Finset ℕ
  L : ρ → Finset J
  ordered : a ≤ b
  prime : ∀ p ∈ (univ.biUnion L).biUnion B ∪ extra, Nat.Prime p
  separate : Pairwise (Disjoint on B)
  lists : Pairwise (Disjoint on L)

namespace BandPlan

variable {J ρ : Type*} [Fintype ρ] (D : BandPlan J ρ)

def choices (K : ℕ) := patterns D.L K

def interval (T : Finset J) : SieveInterval where
  a := D.a
  b := D.b
  j := D.j
  extra := D.extra
  band := forbidden D.B D.L T
  ordered := D.ordered
  prime := by
    intro p hp
    apply D.prime
    rcases mem_union.mp hp with h | h
    · obtain ⟨t,ht,hp⟩ := mem_biUnion.mp h
      exact mem_union_left _ (mem_biUnion.mpr ⟨t,(mem_sdiff.mp ht).1,hp⟩)
    · exact mem_union_right _ h

def failsAll (K n : ℕ) : Prop :=
  n ∈ Ico D.a D.b ∧ ∀ r, ((D.L r).filter fun j => ¬emptyBand D.B j n).card < K

theorem cover {K n : ℕ} (h : D.failsAll K n) :
    ∃ T ∈ D.choices K, n ∈ (D.interval T).candidates := by
  obtain ⟨T, hT, ht⟩ := failing_cover D.B D.L K n h.2
  exact ⟨T, hT, mem_filter.mpr ⟨h.1, ht⟩⟩

def coin (K : ℕ) := ∏ r, listShare K (D.L r).card

def totalUpper (K : ℕ) (T : ℝ) :=
  ∑ A ∈ D.choices K, (D.interval A).upper T

def budget (K : ℕ) (ε T : ℝ) : ℝ :=
  (D.b - (D.a : ℝ)) * (2 ^ (Fintype.card ρ * (K-1) + 1) * T + ε) * D.coin K

/-- The unweighted, computable sieve error and the local Mertens errors. -/
structure Accuracy (K : ℕ) (ε : ℝ) : Prop where
  bands : ∃ e : J → ℝ,
    (∀ j ∈ univ.biUnion D.L, |2 * density (D.B j) - 1| ≤ e j) ∧
    (∑ j ∈ univ.biUnion D.L, e j) ≤ 1/2
  rounding : ∀ A ∈ D.choices K, (D.interval A).cost ≤
    (D.b - (D.a : ℝ)) * ε * (1/2:ℝ) ^ (univ.biUnion D.L).card

theorem totalUpper_nonneg (K : ℕ) {T : ℝ} (ht : 0 ≤ T) : 0 ≤ D.totalUpper K T :=
  sum_nonneg fun A _ => (D.interval A).upper_nonneg ht

theorem totalUpper_bound (K : ℕ) {T ε : ℝ} (ht : 0 ≤ T) (ha : D.Accuracy K ε) :
    D.totalUpper K T ≤ D.budget K ε T := by
  obtain ⟨e,he,hs⟩ := ha.bands
  have hd := all_forbidden_cost D.B D.L K D.separate D.lists e he hs
  have hH : 0 ≤ (D.b - (D.a : ℝ)) := sub_nonneg.mpr (by exact_mod_cast D.ordered)
  let H := D.b - (D.a : ℝ)
  have herr : (∑ A ∈ D.choices K, (D.interval A).cost) ≤ H * ε * D.coin K := by
    refine (sum_le_sum ha.rounding).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, choices, coin, ← fair_patterns D.L K D.lists]
    unfold H
    ring
  change (∑ A ∈ D.choices K, (H * (density (forbidden D.B D.L A) * T) +
    (D.interval A).cost)) ≤ _
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd ht) hH) herr).trans_eq ?_
  unfold budget coin H
  ring

end BandPlan

end BeyondBox.SiftTuples
