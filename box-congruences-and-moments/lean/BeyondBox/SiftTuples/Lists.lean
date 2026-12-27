module

public import BeyondBox.SiftTuples.Mass
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting failure patterns over the lists of prime bands
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open scoped Function

variable {ι ρ : Type*}

/-- The exact fair probability of fewer than K occupied bands in a list of size n. -/
def listShare (K n : ℕ) : ℝ :=
  (1/2:ℝ) ^ n * ∑ d ∈ range K, (n.choose d : ℝ)

/-- All patterns of occupancy admitted in a failing list. -/
def allowed (J : Finset ι) (K : ℕ) := J.powerset.filter fun T => T.card < K

theorem allowed_card (J : Finset ι) (K : ℕ) :
    (allowed J K).card = ∑ d ∈ range K, J.card.choose d := by
  have he : allowed J K = (range K).biUnion (fun d => powersetCard d J) := by
    ext T
    simp [allowed, mem_powersetCard, and_comm]
  rw [he, card_biUnion]
  · exact sum_congr rfl fun d _ => card_powersetCard d J
  intro i _ j _ h
  exact disjoint_left.mpr fun _ hi hj => h
    ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

variable [Fintype ρ]

/-- Occupancy sets of simultaneous failures in all lists. -/
def patterns (L : ρ → Finset ι) (K : ℕ) : Finset (Finset ι) :=
  (univ.biUnion L).powerset.filter fun T => ∀ r, (T ∩ L r).card < K

theorem patterns_mem {L : ρ → Finset ι} {K : ℕ} {T : Finset ι} :
    T ∈ patterns L K ↔ T ⊆ univ.biUnion L ∧ ∀ r, (T ∩ L r).card < K := by
  simp [patterns]

/-- A split into disjoint lists gives independent choices of patterns. -/
theorem patterns_card (L : ρ → Finset ι) (K : ℕ) (hd : Pairwise (Disjoint on L)) :
    (patterns L K).card = ∏ r, ∑ d ∈ range K, (L r).card.choose d := by
  let F := Fintype.piFinset fun r => allowed (L r) K
  have hc : F.card = ∏ r, ∑ d ∈ range K, (L r).card.choose d := by
    unfold F
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun _ _ => allowed_card _ _
  have hmem : ∀ x ∈ F, ∀ r, x r ⊆ L r ∧ (x r).card < K := by
    intro x hx r
    have h := Fintype.mem_piFinset.mp hx r
    exact ⟨mem_powerset.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have hproj : ∀ x ∈ F, ∀ r, univ.biUnion x ∩ L r = x r := by
    intro x hx r
    ext j
    constructor
    · intro h
      obtain ⟨hu, hr⟩ := mem_inter.mp h
      obtain ⟨k, _, hk⟩ := mem_biUnion.mp hu
      by_cases he : k = r
      · exact he ▸ hk
      · exact (disjoint_left.mp (hd he) ((hmem x hx k).1 hk) hr).elim
    · intro h
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨r, mem_univ _, h⟩, (hmem x hx r).1 h⟩
  rw [← hc]
  refine card_bij' (fun T _ r => T ∩ L r) (fun x _ => univ.biUnion x) ?_ ?_ ?_ ?_
  · intro T hT
    refine Fintype.mem_piFinset.mpr fun r => mem_filter.mpr ⟨?_, (patterns_mem.mp hT).2 r⟩
    exact mem_powerset.mpr inter_subset_right
  · intro x hx
    refine patterns_mem.mpr ⟨?_, fun r => ?_⟩
    · intro j hj
      obtain ⟨r, h, hr⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨r, h, (hmem x hx r).1 hr⟩
    · rw [hproj x hx]
      exact (hmem x hx r).2
  · intro T hT
    ext j
    constructor
    · intro h
      obtain ⟨_, _, hj⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hj).1
    · intro h
      obtain ⟨r, hr, hj⟩ := mem_biUnion.mp ((patterns_mem.mp hT).1 h)
      exact mem_biUnion.mpr ⟨r, hr, mem_inter.mpr ⟨h, hj⟩⟩
  · exact fun x hx => funext (hproj x hx)

theorem fair_patterns (L : ρ → Finset ι) (K : ℕ) (hd : Pairwise (Disjoint on L)) :
    (patterns L K).card * (1/2:ℝ) ^ (univ.biUnion L).card =
      ∏ r, listShare K (L r).card := by
  rw [patterns_card L K hd, card_biUnion (fun _ _ _ _ h => hd h),
    Nat.cast_prod, ← prod_pow_eq_pow_sum]
  unfold listShare
  rw [prod_mul_distrib, mul_comm]
  simp only [Nat.cast_sum]

end BeyondBox.SiftTuples
