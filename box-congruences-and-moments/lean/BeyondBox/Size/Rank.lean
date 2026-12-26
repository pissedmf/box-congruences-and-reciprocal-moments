module

public import BeyondBox.Size.Local

/-!
# The rank-one identity and the cost of iterated derivatives
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

open Jet

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _

local instance (i : ι) : Module ℤ (U.F i) := AddCommGroup.toIntModule _

namespace Local

variable {T : Table V} (L : Local T)

theorem rank (A B : Action U) (hA : L.admissible A) (hB : L.admissible B) :
    A.act (U.take L.X) * B.act (U.take L.Y) =
    B.act (U.take L.X) * A.act (U.take L.Y) := by
  rw [Action.induced,Action.induced,Action.induced,Action.induced,
    ← map_mul,← map_mul,U.eq]
  obtain ⟨δ,hδ,he⟩ := L.contact
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with i hi
  rw [map_mul,map_mul]
  exact (hi.2 _ _ (hA i) (hB i)).high hi.1

theorem stay (A : Action U) (hA : L.admissible A) {x : U.Limit}
    (hx : V.Short a x) : V.Short a (A.act x) := by
  obtain ⟨p,rfl,he⟩ := hx
  refine ⟨_,(A.induced p).symm,?_⟩
  filter_upwards [he] with i hi
  rw [A.read]
  exact (hA i).stable hi

theorem jets (A : Action U) (hA : L.admissible A) {x : U.Ring}
    (hx : ∀ᶠ i in U.l, U.read i x ∈ V.S 1 i) :
    V.HasCost A.act (U.take x) 1 := by
  intro n
  induction n with
  | zero => exact ⟨x,rfl,hx⟩
  | succ n ih =>
    rw [Jet.step]
    exact L.stay A hA ih

def main : Action U := (L.realize (W := 0) (fun _ => none)).choose

theorem belongs : L.admissible L.main :=
  (L.realize (W := 0) (fun _ => none)).choose_spec.1

theorem active : L.main.act (U.take L.X) ≠ 0 := by
  rw [main,(L.realize (W := 0) (fun _ => none)).choose_spec.2]
  exact T.live

def direction : Direction U.Limit where
  X := U.take L.X
  Y := U.take L.Y
  allowed := {D | ∃ A, L.admissible A ∧ A.act = D}
  bracket := by
    rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    exact ⟨A.bracket B,fun i => (hA i).bracket (hB i),A.commutator B⟩
  main := L.main.act
  admissible := ⟨_,L.belongs,rfl⟩
  active := L.active
  plane := by
    rintro _ ⟨A,hA,rfl⟩
    exact L.rank _ _ L.belongs hA

theorem realizes : T.Realizes L.direction := by
  intro W j
  obtain ⟨A,hA,he⟩ := L.realize j
  exact ⟨A.act,⟨_,hA,rfl⟩,he,L.jets A hA L.first,L.jets A hA L.second⟩

end Local

end BeyondBox.Size
