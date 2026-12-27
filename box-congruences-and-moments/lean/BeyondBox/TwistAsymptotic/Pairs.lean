module

public import BeyondBox.TwistAsymptotic.Floor
public import BeyondBox.TwistAsymptotic.OnePoint
public import BeyondBox.TwistRank.Pairs

/-!
# From independent pairs to the finite correction formula
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistAsymptotic

variable {A B : ℤ} {H : ℕ → ℚ → ℝ} {C c : ℝ} {w : ℕ}
  {U : ℝ → Finset ((ℕ × ℚ) × ℚ)}

/-- Make the discarded rows explicit, and charge each of their
directions either to a fixed finite set or to an independent pair. -/
theorem multiplicity_of_pairs (g : HeightData A B H C) (hc : 0 < c)
    (hsplit : PairCases A B H C c w U)
    (bound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X in atTop, ((U X).card : ℝ) ≤ K * X ^ (1 / 3 : ℝ)) :
    MultiplicityData positiveTwists (pointRows A B H C) w c := by
  obtain ⟨D₀, hcases⟩ := hsplit
  obtain ⟨K, _, hb⟩ := bound
  let Y := max D₀ (Real.exp (floorThreshold c (floorCost A B C)))
  let Z := directions (positiveTwists Y) (pointRows A B H C (c - 1 / 8) Y)
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨floorCost A B C, Z, K, hz, ?_⟩
  filter_upwards [hcases, hb] with X hcase hu
  let paired := fun d : ℕ =>
    ∀ x ∈ rescale (pointRows A B H C) c X 1 d, ∃ y, ((d, x), y) ∈ U X
  let T := (positiveTwists X).filter fun d : ℕ => (d : ℝ) ≤ Y
  let E := (positiveTwists X).filter fun d : ℕ => (d : ℝ) ≤ Y ∨ paired d
  have hsub : T ⊆ E := by
    intro d hd
    obtain ⟨hd, hy⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd, Or.inl hy⟩
  have hT : T ⊆ positiveTwists Y := by
    intro d hd
    obtain ⟨hd, hy⟩ := mem_filter.mp hd
    obtain ⟨hp, _, hs⟩ := positiveTwists_mem.mp hd
    exact positiveTwists_mem.mpr ⟨hp, hy, hs⟩
  refine ⟨E, ⟨filter_subset _ _, fun d hd _ hk => rescale_sub g hc hd hk, ?_⟩,
    ⟨T, U X, hsub, ?_, hu, ?_⟩⟩
  · intro d hd he hs
    have hn : ¬ ((d : ℝ) ≤ Y ∨ paired d) := fun hd' => he (mem_filter.mpr ⟨hd, hd'⟩)
    have hdy := lt_of_not_ge (fun h => hn (Or.inl h))
    obtain ⟨hl, hu'⟩ := max_lt_iff.mp hdy
    have hd1 : 1 ≤ d := (positiveTwists_mem.mp hd).1
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd1
    have hline := (hcase d hd hl hs).resolve_right (fun h => hn (Or.inr h))
    obtain ⟨x, hx, hh, hf⟩ := hline
    change x ∈ rescale (pointRows A B H C) c X 1 d at hx
    rw [rescale_one] at hx
    exact ⟨Real.log_nonneg hd', (Real.lt_log_iff_exp_lt (one_pos.trans_le hd')).mpr hu',
      H d x, hh, canonical_floor g hd hx, hf⟩
  · exact sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.cast_nonneg _)
  · intro d hd ht
    obtain ⟨hd, h⟩ := mem_filter.mp hd
    have hh := h.resolve_left fun h' => ht (mem_filter.mpr ⟨hd, h'⟩)
    unfold paired at hh
    rwa [rescale_one] at hh

/-- The pair projection can be supplied by the higher-rank component. -/
theorem multiplicity_of_projection {V : Type*} (P : ℝ → Finset V)
    (g : HeightData A B H C) (hc : 0 < c) (hcases : PairCases A B H C c w U)
    (hp : TwistRank.count P =O[atTop] fun X => X ^ (1 / 3 : ℝ))
    (hu : ∀ᶠ X in atTop, (U X).card ≤ (P X).card) :
    MultiplicityData positiveTwists (pointRows A B H C) w c :=
  multiplicity_of_pairs g hc hcases (TwistRank.ordered_pair_projection P U hp hu)

/-- In the first range the independent-pair theorem controls the entire
difference between the directional and occupied-twist counts. -/
theorem first_error_of_projection {V : Type*} (P : ℝ → Finset V) {α : ℝ}
    (g : HeightData A B H C) (ha : 0 < α) (ha' : α < 3 / 8)
    (hcases : PairCases A B H C (1 / 8 + α) w U)
    (hp : TwistRank.count P =O[atTop] fun X => X ^ (1 / 3 : ℝ))
    (hu : ∀ᶠ X in atTop, (U X).card ≤ (P X).card) :
    ∃ K : ℝ, ∀ᶠ X in atTop, |directionCount A B H C α X - (w : ℝ) * N A B H C α X| ≤
      K * X ^ (1 / 3 : ℝ) :=
  first_error ha ha' (multiplicity_of_projection P g (by linarith) hcases hp hu)

end BeyondBox.TwistAsymptotic
