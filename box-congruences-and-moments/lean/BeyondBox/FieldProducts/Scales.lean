module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Independent scales in a common discriminant range
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldProducts

variable (J : Type*) [Fintype J] [Nonempty J]

/-- A box in a simplex, with the unused coordinate absorbing the slack. -/
theorem simplex_box (a₀ L : ℕ) :
    ∃ u : Finset (J → ℕ), u.card = (L + 1) ^ (Fintype.card J - 1) ∧
      ∀ a ∈ u, (∀ j, a₀ ≤ a j) ∧ (∑ j, a j) = Fintype.card J * (a₀ + L) := by
  let i : J := Classical.arbitrary J
  let s : J → Finset ℕ := fun j ↦ if j = i then {0} else range (L + 1)
  let w := Fintype.piFinset s
  let f : (J → ℕ) → J → ℕ := fun t j ↦
    a₀ + t j + if j = i then Fintype.card J * L - ∑ k, t k else 0
  have hi (t) (ht : t ∈ w) : t i = 0 := by
    simpa [s] using Fintype.mem_piFinset.mp ht i
  have hinj : Set.InjOn f ↑w := by
    intro t ht v hv htv
    funext j
    by_cases h : j = i
    · rw [h, hi t ht, hi v hv]
    · simpa [f, h] using congrFun htv j
  refine ⟨w.image f, ?_, ?_⟩
  · rw [card_image_of_injOn hinj, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i)]
    simp only [s, ↓reduceIte, card_singleton, one_mul]
    calc
      _ = ∏ _j ∈ univ.erase i, (L + 1) := by
        refine prod_congr rfl fun j hj ↦ ?_
        simp [(mem_erase.mp hj).1]
      _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ _), card_univ]
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    have hsum : (∑ j, t j) ≤ Fintype.card J * L := by
      calc
        _ ≤ ∑ _j : J, L := by
          refine sum_le_sum fun j _ ↦ ?_
          by_cases h : j = i
          · rw [h, hi t ht]
            exact Nat.zero_le _
          · have htj := Fintype.mem_piFinset.mp ht j
            simpa [s, h] using htj
        _ = _ := by simp
    refine ⟨fun j ↦ Nat.le_add_right_of_le (Nat.le_add_right _ _), ?_⟩
    simp only [f, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
      Fintype.sum_ite_eq', Nat.mul_add]
    omega

variable {J} {A : J → Type*}

/-- Different scale vectors from one simplex produce disjoint sets of tuples. -/
theorem scale_tuples (s : ∀ j, ℕ → Finset (A j)) {a₀ : ℕ} {B C p : ℝ}
    (hB : 0 < B) (hC : 0 < C)
    (size : ∀ j a, a₀ ≤ a → C * (B ^ a) ^ p ≤ ((s j a).card : ℝ))
    (sep : ∀ j a b, a₀ ≤ a → a₀ ≤ b → a ≠ b → Disjoint (s j a) (s j b))
    (L : ℕ) :
    ∃ t : Finset (∀ j, A j),
      (↑L + 1 : ℝ) ^ (Fintype.card J - 1) *
        (C ^ Fintype.card J * (B ^ (Fintype.card J * (a₀ + L))) ^ p) ≤ t.card ∧
      ∀ x ∈ t, ∃ a : J → ℕ, (∀ j, a₀ ≤ a j ∧ x j ∈ s j (a j)) ∧
        (∑ j, a j) = Fintype.card J * (a₀ + L) := by
  obtain ⟨u, hu, hu'⟩ := simplex_box J a₀ L
  let b (a : J → ℕ) := Fintype.piFinset fun j ↦ s j (a j)
  have hd : (↑u : Set (J → ℕ)).PairwiseDisjoint b := by
    intro a ha a' ha' hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact Fintype.piFinset_disjoint_of_disjoint (fun i ↦ s i (a i))
      (fun i ↦ s i (a' i)) (a := j) (sep j _ _ ((hu' a ha).1 j) ((hu' a' ha').1 j) hj)
  refine ⟨u.biUnion b, ?_, ?_⟩
  · rw [card_biUnion hd, Nat.cast_sum]
    let c := C ^ Fintype.card J * (B ^ (Fintype.card J * (a₀ + L))) ^ p
    calc
      _ = ∑ _a ∈ u, c := by rw [sum_const, nsmul_eq_mul, hu, Nat.cast_pow,
                                      Nat.cast_add, Nat.cast_one]
      _ ≤ _ := by
        refine sum_le_sum fun a ha ↦ ?_
        unfold b c
        rw [Fintype.card_piFinset, Nat.cast_prod, ← (hu' a ha).2]
        calc
          _ = ∏ j, C * (B ^ a j) ^ p := by
            have hpow (n : ℕ) : (B ^ n) ^ p = (B ^ p) ^ n := by
              rw [← Real.rpow_natCast_mul hB.le, mul_comm, Real.rpow_mul hB.le,
                Real.rpow_natCast]
            simp_rw [hpow]
            rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum]
          _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun j _ ↦ size j _ ((hu' a ha).1 j)
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    exact ⟨a, fun j ↦ ⟨(hu' a ha).1 j, Fintype.mem_piFinset.mp hxa j⟩, (hu' a ha).2⟩

end BeyondBox.FieldProducts
