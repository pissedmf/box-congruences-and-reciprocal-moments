module

public import BeyondBox.PlaneGlobal.Linear
public import BeyondBox.PlaneGlobal.Weights

/-!
# The unscaled digit and table coordinates as polynomial observables
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments.Dimension BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ : ℝ}
  (T : Frozen k (Fin 2) γ δ)

def entry (z : Fin T.A.vars → k) (c : T.C) (a : Slot (T.m c)) :=
  if T.l c ≤ a.2.val then T.table c a.1 a.2.val (eval z ∘ T.digits a.1) else 0

def tuple (z : Fin T.A.vars → k) : Indices T → k :=
  Sum.elim (fun i => eval z (T.digits i.1 i.2)) (fun u => entry T z u.1 u.2)

def image := tuple T '' T.A.locus

def observe : Indices T → MvPolynomial (Fin T.A.vars) k :=
  Sum.elim (fun i => T.digits i.1 i.2)
    (fun u => if T.l u.1 ≤ u.2.2.val then
      read C (T.table u.1 u.2.1 u.2.2.val) (T.digits u.2.1) else 0)

theorem observe_eval (z : Fin T.A.vars → k) : eval z ∘ observe T = tuple T z := by
  funext i
  cases i with
  | inl a => rfl
  | inr a =>
    change eval z (if T.l a.1 ≤ a.2.2.val then _ else _) = entry T z a.1 a.2
    rw [entry]
    split
    · rw [map_read,show (eval z).comp C = RingHom.id k from RingHom.ext fun i => eval_C i,
        read_id]
    exact map_zero _

theorem origin : tuple T T.A.origin = 0 := by
  funext i
  cases i with
  | inl a => exact T.origin a.1 a.2
  | inr a =>
    change entry T T.A.origin a.1 a.2 = 0
    have h (i) : eval T.A.origin ∘ T.digits i = 0 := funext (T.origin i)
    simp [entry,h]

theorem image_zero : 0 ∈ image T := ⟨_,T.A.mem,origin T⟩

theorem digit_fibre :
    {z ∈ T.A.locus | tuple T z = tuple T T.A.origin}.Finite := by
  apply T.finiteZero.subset
  rintro z ⟨hz,he⟩
  rw [origin] at he
  exact ⟨hz,fun i j => congrFun he (.inl ⟨i,j⟩)⟩

end BeyondBox.PlaneGlobal
