module

public import BeyondBox.TwistRank.Union
public import BeyondBox.TwistKummer.Supported

/-!
# Adjoining a maximizing tuple to a finite support
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset
open scoped Classical

namespace BeyondBox.TwistRank

variable {D T : Type*} {b : ℝ}

def omitted (R S : ℝ → Finset D) (X : ℝ) : Finset D := R X \ S X

theorem transfer_sets {R V : ℝ → Finset D} (hl : Law b (count V))
    (hr : Saved b (count (omitted R V))) (hv : Saved b (count (omitted V R))) :
    Law b (count R) := by
  apply hl.transfer
  refine (hr.add (hv.scale (-1))).congr ?_
  intro X
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_inter (R X) (V X))
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_inter (V X) (R X))
  rw [inter_comm] at h₂
  push_cast at h₁ h₂
  unfold count omitted
  linarith

/-- The specialization lemma removes at most a fixed finite set per tuple. -/
def FiniteFailure (R : ℝ → Finset D) (V : T → ℝ → Finset D) : Prop :=
  ∀ t, ∃ B : Finset D, ∀ X, V t X ⊆ R X ∪ B

theorem support_law (hb : 0 < b) (R : ℝ → Finset D) (V : T → ℝ → Finset D)
    (hs : TwistKummer.Supported R V) (hf : FiniteFailure R V) (t : T)
    (hl : ∀ s : Finset T, t ∈ s → Law b (count (joined s V))) :
    Law b (count R) := by
  obtain ⟨s, hs⟩ := hs (b / 2) (by linarith)
  have hout : Saved b (count (omitted R (joined s V))) := ⟨b/2, by linarith, hs⟩
  refine transfer_sets (hl (insert t s) (mem_insert_self ..)) ?_ ?_
  · refine hout.mono ?_
    intro X
    rw [abs_of_nonneg (count_nonneg _ _)]
    apply count_mono
    intro d hd
    obtain ⟨h, hn⟩ := mem_sdiff.mp hd
    refine mem_sdiff.mpr ⟨h, ?_⟩
    intro hd
    obtain ⟨u, hu, hdu⟩ := mem_biUnion.mp hd
    exact hn (mem_biUnion.mpr ⟨u, mem_insert_of_mem hu, hdu⟩)
  · choose B hB using hf
    refine (saved_const hb (#((insert t s).biUnion B) : ℝ)).mono ?_
    intro X
    rw [abs_of_nonneg (count_nonneg _ _)]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro d hd
    obtain ⟨hs, h⟩ := mem_sdiff.mp hd
    obtain ⟨u, hu, hd⟩ := mem_biUnion.mp hs
    exact mem_biUnion.mpr ⟨u, hu, (mem_union.mp (hB u X hd)).resolve_left h⟩

theorem support_empty (R : ℝ → Finset D) (V : T → ℝ → Finset D) [IsEmpty T]
    (hs : TwistKummer.Supported R V) (ε : ℝ) (hε : 0 < ε) :
    count R =O[atTop] fun X => X ^ ε := by
  obtain ⟨s, hs⟩ := hs ε hε
  have he : s = ∅ := eq_empty_of_forall_notMem fun t => isEmptyElim t
  simpa only [he, biUnion_empty, sdiff_empty] using! hs

theorem support_bound (hb : 0 < b) (R : ℝ → Finset D) (V : T → ℝ → Finset D)
    (hs : TwistKummer.Supported R V)
    (ho : ∀ t, count (V t) =O[atTop] fun X => X ^ b) :
    count R =O[atTop] fun X => X ^ b := by
  obtain ⟨s, hs⟩ := hs b hb
  have ht : (fun X => ∑ t ∈ s, count (V t) X) =O[atTop] fun X => X ^ b := by
    clear hs
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact isBigO_zero _ _
    | @insert i s hi ih => simp only [sum_insert hi]; exact (ho i).add ih
  refine IsBigO.trans (IsBigO.of_norm_le ?_) (hs.add ht)
  intro X
  rw [Real.norm_eq_abs, abs_of_nonneg (count_nonneg _ _)]
  unfold count
  rw [← Nat.cast_sum, ← Nat.cast_add]
  apply Nat.cast_le.mpr
  let U := joined s V X
  have h : #(R X ∩ U) ≤ ∑ t ∈ s, #(V t X) :=
    (card_le_card inter_subset_right).trans card_biUnion_le
  exact (card_sdiff_add_card_inter (R X) U).symm.le.trans (Nat.add_le_add le_rfl h)

end BeyondBox.TwistRank
