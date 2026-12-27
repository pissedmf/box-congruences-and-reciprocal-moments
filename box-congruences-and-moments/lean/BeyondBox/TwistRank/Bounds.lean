module

public import BeyondBox.TwistRank.Tate

/-!
# The two numerical restrictions on the twist exponent
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.TwistRank

variable {T : Type*} {r : ℕ} {c : ℝ}

theorem beta_cap (S : T → Shape r) (hc : 0 < c) (k : ℕ)
    (hk : 0 < k) (hkg : ∀ t, k ≤ (S t).genus + 1) :
    beta S c ≤ min (2*c) (1 / (k : ℝ)) := by
  by_cases he : IsEmpty T
  · rw [beta_empty S]
    positivity
  obtain ⟨t⟩ := not_isEmpty_iff.mp he
  obtain ⟨u,hu,-⟩ := beta_attained S hc t
  exact hu.le.trans ((S u).rate_le hc hk (hkg u))

theorem rank_cap (S : T → Shape r) (hc : 0 < c) :
    beta S c ≤ min (2*c) (1 / (r + 1 : ℝ)) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    beta_cap S hc (r+1) (Nat.succ_pos r) (fun t => Nat.succ_le_succ (S t).rank_le)

theorem three_cycle_cap {O L K : Type*} [CommRing O] [Field L]
    [Field K] [IsAlgClosed K] [CharP K 2] (S : T → Shape r) (hc : 0 < c)
    (hr : 2 ≤ r) (hT : ∀ t, TateAction O L K r (S t).genus) :
    beta S c ≤ 1 / (((3*r+1)/2 : ℕ) : ℝ) := by
  refine (beta_cap S hc ((3*r+1)/2) (by omega) ?_).trans (min_le_right _ _)
  intro t
  have := (hT t).bound
  omega

end BeyondBox.TwistRank
