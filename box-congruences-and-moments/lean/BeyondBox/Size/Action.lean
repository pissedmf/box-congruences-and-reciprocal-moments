module

public import BeyondBox.Size.Complexity

/-!
# Valuation-preserving derivations on the limiting field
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

structure Action (U : Stream ι) where
  op : ∀ i, Derivation ℤ (U.F i) (U.F i)
  good : ∀ i x t, (U.D i).high x t → (U.D i).high (op i x) t

namespace Action

variable (B A : Action U)

def move (x : U.Ring) : U.Ring :=
  ⟨fun i => B.op i (U.read i x),fun _ ht =>
    (U.at_level x ht).mono fun _ hi => B.good _ _ _ hi⟩

theorem read (x : U.Ring) (i) : U.read i (B.move x) = B.op i (U.read i x) := rfl

def apply (x : U.Limit) : U.Limit := U.take (B.move (U.lift x).choose)

theorem step (x : U.Ring) : B.apply (U.take x) = U.take (B.move x) := by
  obtain ⟨t,ht,he⟩ := (U.eq _ _).mp (U.lift (U.take x)).choose_spec
  rw [apply,U.eq]
  refine ⟨t,ht,?_⟩
  filter_upwards [he] with i hi
  rw [read,read,← map_sub]
  exact B.good _ _ _ hi

def add : U.Limit →+ U.Limit where
  toFun := B.apply
  map_zero' := by
    rw [← map_zero U.take,B.step]
    congr 1
    apply Subtype.ext
    funext i
    exact (map_zero (B.op i))
  map_add' x y := by
    obtain ⟨p,rfl⟩ := U.lift x
    obtain ⟨q,rfl⟩ := U.lift y
    rw [← map_add,B.step,B.step,B.step,← map_add]
    apply congrArg U.take
    apply Subtype.ext
    funext i
    exact map_add (B.op i) (U.read i p) (U.read i q)

def Leibniz {L : Type} [Field L] (d : L →+ L)
    (h : ∀ x y, d (x*y) = x*d y+y*d x) : Derivation ℤ L L :=
  Derivation.mk' d.toIntLinearMap h

def act : Derivation ℤ U.Limit U.Limit :=
  Leibniz B.add (by
    intro x y
    change B.apply (x*y) = x * B.apply y + y * B.apply x
    obtain ⟨p,rfl⟩ := U.lift x
    obtain ⟨q,rfl⟩ := U.lift y
    rw [← map_mul,B.step,B.step,B.step,← map_mul,← map_mul,← map_add]
    apply congrArg U.take
    apply Subtype.ext
    funext i
    exact Derivation.leibniz (B.op i) (U.read i p) (U.read i q))

theorem induced (x : U.Ring) : B.act (U.take x) = U.take (B.move x) := B.step x

def bracket : Action U where
  op i := ⁅B.op i,A.op i⁆
  good i x t h := by
    rw [Derivation.commutator_apply,sub_eq_add_neg]
    exact (U.D i).add (B.good _ _ _ (A.good _ _ _ h))
      ((U.D i).neg (A.good _ _ _ (B.good _ _ _ h)))

abbrev comm {L : Type} [Field L] (B A : Derivation ℤ L L) := ⁅B,A⁆

theorem comm_apply {L : Type} [Field L] (B A : Derivation ℤ L L) (x : L) :
    comm B A x = B (A x) - A (B x) := Derivation.commutator_apply _

theorem commutator : (B.bracket A).act = comm B.act A.act := by
  ext x
  obtain ⟨p,rfl⟩ := U.lift x
  rw [comm_apply,induced,induced,induced,induced,induced,← map_sub]
  apply congrArg U.take
  apply Subtype.ext
  funext i
  exact Derivation.commutator_apply (D1 := B.op i) (D2 := A.op i) (U.read i p)

end Action

end BeyondBox.Size
