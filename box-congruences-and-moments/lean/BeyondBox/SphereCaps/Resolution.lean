module

public import BeyondBox.SphereCaps.Graph
public import BeyondBox.SphereCaps.Classes
public import BoxMoments.Vojta.Specialization

/-!
# The geometric realization needed for the diagonal comparison
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.SphereCaps

/-- Smooth projective fixed pairs with empty boundary and a compatible
presentation for the upstream truncated inequality. -/
def EmptyPair (Y : FixedPair) :=
  BoxMoments.Vojta.compatible Y ∧ Y.D = ∅ ∧ ∀ x, Y.contacts x = ∅

/-- The remaining scheme construction. The graph belongs to one fixed
projective embedding. The three specified heights must come from its
divisor classes. No choice here depends on a moving cap or level. -/
structure Resolution (Q : Form) (t : ℕ) where
  j : Fin t
  Y : FixedPair
  empty : EmptyPair Y
  inverse : Graph Q j Y
  machine : HeightGroup Y.datum
  classes : Classes machine t
  hyperplane : machine.represents classes.hyperplane inverse.H
  differences : machine.represents classes.differences inverse.D
  canonical : machine.represents classes.canonical Y.datum.canonical

variable {Q : Form} {t : ℕ}

theorem Resolution.model (R : Resolution Q t) (ht : 6 < t) :
    Nonempty (Model Q R.j (FixedPair.dataOf EmptyPair)) := by
  obtain ⟨e,f,C,hC,hg⟩ := R.classes.generic_control (by omega) R.hyperplane
    R.differences R.canonical R.inverse.B.A
  refine ⟨{
    Y := R.Y.datum
    allowed := ⟨R.Y,R.empty,rfl⟩
    H := R.inverse.H
    D := R.inverse.D
    E := e
    residual := R.classes.residual
    F := f
    m := R.inverse.n
    coordinates := R.inverse.coordinates.p
    C := C
    empty := ?_
    geometry := hg
    lift := ?_ }⟩
  · intro y
    change R.Y.count y = 0
    simp [FixedPair.count,R.empty.2.2 y]
  intro s hs
  obtain ⟨P,hp,h⟩ := R.inverse.lift (by omega) s hs
  refine ⟨P,hp,fun v hv hr he => ?_⟩
  obtain ⟨hd,y,hy,hH,hD,ha⟩ := h v hv hr he
  exact ⟨hd,y,hy,hH,hD,ha.trans (add_le_add_right hC _)⟩

def DiagonalData (Q : Form) : Prop :=
  ∀ t : ℕ, 6 < t → Nonempty (Resolution Q t)

theorem DiagonalData.models (h : DiagonalData Q) :
    Models Q (FixedPair.dataOf EmptyPair) := by
  intro t ht
  obtain ⟨R⟩ := h t ht
  exact ⟨R.j,R.model ht⟩

end BeyondBox.SphereCaps
