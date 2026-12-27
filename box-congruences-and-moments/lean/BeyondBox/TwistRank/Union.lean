module

public import BeyondBox.TwistRank.Powers
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Positivity

/-!
# Distinct objects in a finite union
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset
open scoped Classical

namespace BeyondBox.TwistRank

variable {D ι : Type*} {b : ℝ}

def joined (s : Finset ι) (V : ι → ℝ → Finset D) (X : ℝ) :=
  s.biUnion fun i => V i X

theorem count_nonneg (S : ℝ → Finset D) (X : ℝ) : 0 ≤ count S X := by
  unfold count
  positivity

theorem count_mono {S T : ℝ → Finset D} {X : ℝ} (h : S X ⊆ T X) :
    count S X ≤ count T X := Nat.cast_le.mpr (card_le_card h)

theorem saved_joined (s : Finset ι) (V : ι → ℝ → Finset D)
    (h : ∀ i ∈ s, Saved b (count (V i))) : Saved b (count (joined s V)) := by
  refine (saved_sum s (u := fun i => count (V i)) h).mono ?_
  intro X
  rw [abs_of_nonneg (count_nonneg _ _)]
  unfold count joined
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

theorem leading_union (s : Finset ι) (V : ι → ℝ → Finset D) (a : ι → ℝ)
    (hl : ∀ i ∈ s, Leading b (a i) (count (V i)))
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Saved b (count fun X => V i X ∩ V j X)) :
    Leading b (∑ i ∈ s, a i) (count (joined s V)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, Leading, count, joined, biUnion_empty, card_empty,
      Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨b - 1, by linarith, isBigO_zero _ _⟩
  | @insert i s hi ih =>
    have hi' := mem_insert_self i s
    have incl : ∀ j ∈ s, j ∈ insert i s := fun _ h => mem_insert_of_mem h
    have ht := ih (fun j h => hl j (incl j h))
      (fun j h k h' => hp j (incl j h) k (incl k h'))
    have hover : Saved b (count fun X => V i X ∩ joined s V X) := by
      have aux := saved_joined (b := b) s (fun j X => V i X ∩ V j X)
        (fun j h => hp i hi' j (incl j h) (by rintro rfl; contradiction))
      refine aux.congr ?_
      intro X
      simp only [count, joined, inter_biUnion]
    rw [sum_insert hi]
    refine ((hl i hi').add ht).transfer ?_
    refine (hover.scale (-1)).congr ?_
    intro X
    change -1 * (#(V i X ∩ joined s V X) : ℝ) =
      (#(joined (insert i s) V X) : ℝ) - ((#(V i X) : ℝ) + (#(joined s V X) : ℝ))
    have he : joined (insert i s) V X = V i X ∪ joined s V X := by
      simp only [joined, biUnion_insert]
    rw [he]
    have hcard := congrArg (Nat.cast : ℕ → ℝ)
      (card_union_add_card_inter (V i X) (joined s V X))
    push_cast at hcard
    linarith

/-- The coefficient is the sum over the classes of largest exponent.
Classes of strictly smaller exponent require no disjointness estimate. -/
theorem law_union (s : Finset ι) (V : ι → ℝ → Finset D) (e : ι → ℝ)
    (he : ∀ i ∈ s, e i ≤ b) (hm : ∃ i ∈ s, e i = b)
    (hl : ∀ i ∈ s, Law (e i) (count (V i)))
    (hp : ∀ i ∈ s, e i = b → ∀ j ∈ s, e j = b → i ≠ j →
      Saved b (count fun X => V i X ∩ V j X)) :
    Law b (count (joined s V)) := by
  have localLaw (i : ι) (hi : i ∈ s) : ∃ a : ℝ,
      0 ≤ a ∧ (e i = b → 0 < a) ∧ Leading b a (count (V i)) := by
    rcases (he i hi).lt_or_eq with h | h
    · refine ⟨0, le_rfl, fun h' => (h.ne h').elim, e i, h, ?_⟩
      simpa only [zero_mul, sub_zero] using (hl i hi).bound
    · obtain ⟨a, ha, ha'⟩ := hl i hi
      exact ⟨a, ha.le, fun _ => ha, h ▸ ha'⟩
  choose! a ha hap hlead using localLaw
  obtain ⟨k, hk, hkb⟩ := hm
  refine ⟨∑ i ∈ s, a i, sum_pos' ha ⟨k, hk, hap k hk hkb⟩,
    leading_union s V a hlead ?_⟩
  intro i hi j hj hne
  rcases (he i hi).lt_or_eq with h | h
  · refine Saved.mono (show Saved b (count (V i)) from ⟨_,h,(hl i hi).bound⟩) ?_
    intro X
    rw [abs_of_nonneg (count_nonneg _ _)]
    exact count_mono inter_subset_left
  rcases (he j hj).lt_or_eq with h' | h'
  · refine Saved.mono (show Saved b (count (V j)) from ⟨_,h',(hl j hj).bound⟩) ?_
    intro X
    rw [abs_of_nonneg (count_nonneg _ _)]
    exact count_mono inter_subset_right
  exact hp i hi h j hj h' hne

end BeyondBox.TwistRank
