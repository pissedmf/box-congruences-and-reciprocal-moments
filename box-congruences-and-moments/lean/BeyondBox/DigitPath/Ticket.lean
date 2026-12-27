module

public import BeyondBox.DigitPath.Frost

/-!
# Finite tests and exact rational expectations on cylinders
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open MeasureTheory

/-- A finite rational test applied to the convergent at one fixed depth. -/
structure Ticket where
  depth : ℕ
  test : ℚ → Bool

def Hit (f : ℕ → ℕ) (T : Ticket) := T.test (rat f T.depth) = true

namespace Law

variable (A : Law)

/-- Unnormalised expected charge of a test, restricted to an address interval. -/
def costAt (T : Ticket) (v : Node) : ℕ → ℚ
  | 0 => if T.test (frac v.p) then v.mass else 0
  | k+1 => ∑ j ∈ A.kids v, costAt T (A.child v j) k

def Cost (T : Ticket) := A.costAt T root T.depth

def zone (T : Ticket) (v : Node) := {x ∈ v.room | Hit (A.path x) T}

variable {A} {v : Node} {T : Ticket} {s K r : ℝ}

theorem zone_finite (A : Law) (v : Node) (T : Ticket) : volume (A.zone T v) ≠ ⊤ :=
  ne_top_of_le_ne_top v.finite (measure_mono (fun _ hx => hx.1))

theorem Legal.zone_eq (h : A.Legal v) (T : Ticket) :
    A.zone T v = ⋃ j ∈ A.kids v, A.zone T (A.child v j) := by
  ext x
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨hx,ht⟩
    obtain ⟨i,hi,hr⟩ := h.cover hx
    exact ⟨i,hi,hr,ht⟩
  rintro ⟨i,hi,hx,ht⟩
  exact ⟨h.sub hi hx,ht⟩

theorem Legal.expected (h : A.Legal v) {k : ℕ} (ht : T.depth = v.level+k) :
    MeasurableSet (A.zone T v) ∧ volume.real (A.zone T v) = A.costAt T v k := by
  induction k generalizing v with
  | zero =>
    have he : A.zone T v = if T.test (frac v.p) then v.room else ∅ := by
      ext x
      by_cases hx : x ∈ v.room
      · simp [zone,Hit,ht,h.rat_eq hx,hx]
      simp [zone,hx]
    rw [he,costAt]
    split
    · exact ⟨v.measurable,h.room_measure⟩
    exact ⟨MeasurableSet.empty,by simp⟩
  | succ k ih =>
    have hh (j) (hj : j ∈ A.kids v) := ih (h.step hj)
      (by change T.depth = v.level+1+k; omega)
    have hd : (↑(A.kids v) : Set ℕ).PairwiseDisjoint
        (fun j => A.zone T (A.child v j)) :=
      fun _ hi _ hj hij => (h.disjoint hi hj hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
    rw [h.zone_eq]
    refine ⟨MeasurableSet.biUnion (Finset.countable_toSet (A.kids v)) (fun j hj => (hh j hj).1),?_⟩
    rw [measureReal_biUnion_finset hd (fun j hj => (hh j hj).1)
      (fun j _ => A.zone_finite _ _),costAt,Rat.cast_sum]
    exact sum_congr rfl (fun j hj => (hh j hj).2)

theorem expected (A : Law) (T : Ticket) :
    MeasurableSet (A.zone T root) ∧ volume.real (A.zone T root) = A.Cost T :=
  Legal.expected Legal.root (by change T.depth = 0 + T.depth; omega)

theorem cost_nonneg (A : Law) (T : Ticket) : 0 ≤ A.Cost T := by
  apply Rat.cast_nonneg (K:=ℝ) |>.mp
  rw [← (A.expected T).2]
  exact measureReal_nonneg

theorem Density.risk (d : A.Density s K) (hs : 0 < s) (hs' : s ≤ 1) (hK : 1 ≤ K)
    (T : Ticket) {ι : Type*} (I : Finset ι) (z : ι → ℝ) (hr : 0 < r)
    (cover : ∀ f, A.Valid f → Hit f T → ∃ i ∈ I, |value f-z i| ≤ r) :
    (A.Cost T:ℝ) ≤ I.card * (4*K*r^s) := by
  let E (i : ι) := {x ∈ A.zone T root | |A.imageValue x-z i| ≤ r}
  have hu : A.zone T root = ⋃ i ∈ I, E i := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      obtain ⟨i,hi,hh⟩ := cover _ (A.path_valid hx.1) hx.2
      exact ⟨i,hi,hx,hh⟩
    rintro ⟨i,_,hx,_⟩
    exact hx
  rw [← (A.expected T).2,hu,← nsmul_eq_mul,← Finset.sum_const]
  exact (measureReal_biUnion_finset_le _ E).trans (sum_le_sum fun i _ =>
    d.frost hs hs' hK hr (fun _ hx => hx.1.1) (z:=z i) (fun _ hx => hx.2))

end Law

end BeyondBox.DigitPath
