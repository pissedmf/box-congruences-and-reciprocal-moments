module

public import BeyondBox.TwistRank.Pilots
public import BeyondBox.TwistRank.Triple
public import BeyondBox.TwistRank.Exclusion

/-!
# Sharp exponents for the three model families
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistRank

variable {T J : Type*} {c : ℝ}

theorem beta_degree_two (S : T → Shape 2) (hc : 0 < c) (t : T)
    (hm : (S t).degree = 2) (hg : ∀ u, (S t).genus ≤ (S u).genus) :
    beta S c = min (2*c) (1 / ((S t).genus + 1 : ℝ)) := by
  have ht : (S t).rate c = min (2*c) (1 / ((S t).genus + 1 : ℝ)) := by
    unfold Shape.rate
    rw [hm, Nat.cast_two, show 4*c/2 = 2*c by ring, min_comm]
  refine (beta_of_max S hc t ?_).trans ht
  intro u
  rw [ht]
  simpa only [Nat.cast_succ] using
    (S u).rate_le hc (Nat.succ_pos _) (Nat.succ_le_succ (hg u))

theorem beta_triple (S : T → Shape 3) (hc : 1/2 ≤ c) (t : T)
    (hg : (S t).genus = 3) (hm : (S t).degree = 8) : beta S c = 1/4 := by
  have hc' : 0 < c := by linarith
  have ht : (S t).rate c = 1 / 4 := by
    unfold Shape.rate
    rw [hg, hm]
    norm_num
    linarith
  refine (beta_of_max S hc' t ?_).trans ht
  intro u
  rw [ht]
  have h := (S u).rate_le hc' (show 0 < 4 by decide)
    (Nat.succ_le_succ (S u).rank_le)
  norm_num at h
  exact h.2

theorem congruent_rate (pos : Bool) (hc : 0 < c) :
    beta (modelShape congruentCurve 2 pos) c = min (2*c) (1/3) := by
  have h := beta_degree_two (modelShape congruentCurve 2 pos) hc (congruentModel pos)
    rfl (fun t => t.shape.rank_le)
  norm_num [modelShape,congruentModel] at h ⊢
  exact h

theorem second_rate (G : SquareGeometry J) (pos : Bool) (hc : 0 < c)
    (hJ : JacobianInput G (modelShape secondCurve 2 pos)) :
    beta (modelShape secondCurve 2 pos) c = min (2*c) (1/4) := by
  have h := beta_degree_two (modelShape secondCurve 2 pos) hc (xarlesModel pos)
    rfl (genus_three_le G _ hJ)
  norm_num [modelShape,xarlesModel] at h ⊢
  exact h

theorem long_rate (hc : 1/2 ≤ c) :
    beta (modelShape longCurve 3 false) c = 1/4 ∧
      beta (modelShape longCurve.inverse 3 true) c = 1/4 :=
  ⟨beta_triple _ hc longModel rfl rfl, beta_triple _ hc longPositiveModel rfl rfl⟩

end BeyondBox.TwistRank
