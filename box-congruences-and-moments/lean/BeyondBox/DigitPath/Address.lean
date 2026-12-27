module

public import BeyondBox.DigitPath.Cell

/-!
# Partitioning a unit interval of addresses with rational cuts
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open MeasureTheory

def Node.room (v : Node) : Set ℝ := Set.Ico ↑v.left ↑(v.left+v.mass)

theorem Node.measurable (v : Node) : MeasurableSet v.room := measurableSet_Ico

theorem Node.finite (v : Node) : volume v.room ≠ ⊤ := by unfold room; finiteness

namespace Law

variable {A : Law} {v : Node} {x : ℝ} {i j : ℕ}

theorem Legal.room_measure (h : A.Legal v) : volume.real v.room = (v.mass:ℝ) := by
  rw [Node.room,Real.volume_real_Ico,Rat.cast_add,add_sub_cancel_left,
    max_eq_left (by exact_mod_cast h.mass_pos.le)]

theorem cut_zero (A : Law) (v : Node) : A.cut v 0 = v.left := by
  simp [cut]

theorem cut_succ (A : Law) (v : Node) (i : ℕ) :
    A.cut v (i+1) = A.cut v i + v.mass * A.weight v (i+1) := by
  rw [cut,cut,sum_Icc_succ_top (by omega : 1 ≤ i+1)]
  ring

theorem child_room (hj : j ∈ A.kids v) :
    (A.child v j).room = Set.Ico (A.cut v (j-1) : ℝ) (A.cut v j : ℝ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hj).1)
  rw [cut_succ]
  rfl

theorem Legal.cut_last (h : A.Legal v) : A.cut v (A.B v.level) = v.left + v.mass := by
  rw [cut,show (∑ j ∈ Icc 1 (A.B v.level), A.weight v j) = 1 from h.weight_sum,mul_one]

theorem Legal.cut_le (h : A.Legal v) (hi : i ≤ j) (hj : j ≤ A.B v.level) :
    (A.cut v i:ℝ) ≤ A.cut v j := by
  apply Rat.cast_le.mpr
  unfold cut
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ h.mass_pos.le) _
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hi)
    (fun k hk _ => (h.weight_pos (Icc_subset_Icc_right hj hk)).le)

theorem Legal.sub (h : A.Legal v) (hj : j ∈ A.kids v) :
    (A.child v j).room ⊆ v.room := by
  rw [child_room hj,Node.room,← h.cut_last,← cut_zero A v]
  have h₁ := (mem_Icc.mp hj).2
  exact Set.Ico_subset_Ico (h.cut_le (Nat.zero_le _) (by omega)) (h.cut_le h₁ le_rfl)

theorem Legal.disjoint (h : A.Legal v) :
    (↑(A.kids v) : Set ℕ).PairwiseDisjoint (fun j => (A.child v j).room) := by
  intro i hi j hj hij
  change Disjoint (A.child v i).room (A.child v j).room
  rw [Set.disjoint_left,child_room hi,child_room hj]
  intro x hx hy
  have hi' := (mem_Icc.mp hi).2
  have hj' := (mem_Icc.mp hj).2
  rcases lt_or_gt_of_ne hij with he|he
  · exact hx.2.not_ge ((h.cut_le (by omega : i ≤ j-1) (by omega)).trans hy.1)
  exact hy.2.not_ge ((h.cut_le (by omega : j ≤ i-1) (by omega)).trans hx.1)

theorem Legal.cover (h : A.Legal v) (hx : x ∈ v.room) :
    ∃ j ∈ A.kids v, x ∈ (A.child v j).room := by
  have he : ∃ j : ℕ, x < (A.cut v j:ℝ) := ⟨A.B v.level,by rw [h.cut_last]; exact hx.2⟩
  let j := Nat.find he
  have hu : j ≤ A.B v.level := Nat.find_min' he (by rw [h.cut_last]; exact hx.2)
  have hv : x < (A.cut v j:ℝ) := Nat.find_spec he
  have hp : 0 < j := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,cut_zero] at hv
    exact hv.not_ge hx.1
  have hj : j ∈ A.kids v := mem_Icc.mpr ⟨hp,hu⟩
  refine ⟨j,hj,?_⟩
  rw [child_room hj]
  exact ⟨le_of_not_gt (Nat.find_min he (show j-1 < j by omega)),hv⟩

variable (A)

def read (x : ℝ) (v : Node) : ℕ :=
  if h : A.Legal v ∧ x ∈ v.room then (h.1.cover h.2).choose else 1

variable {A}

theorem Legal.read_spec (h : A.Legal v) (hx : x ∈ v.room) :
    A.read x v ∈ A.kids v ∧ x ∈ (A.child v (A.read x v)).room := by
  rw [read,dite_eq_left (And.intro h hx)]
  exact (h.cover hx).choose_spec

theorem Legal.read_eq (h : A.Legal v) (hj : j ∈ A.kids v) (hx : x ∈ (A.child v j).room) :
    A.read x v = j := by
  have hi := h.read_spec (h.sub hj hx)
  by_contra he
  exact Set.disjoint_left.mp (h.disjoint hi.1 hj he) hi.2 hx

end Law

end BeyondBox.DigitPath
