module

public import BeyondBox.PlaneGlobal.Coordinates
public import BeyondBox.PlaneGlobal.Model

/-!
# Linear relations on the special fibre of the scaled graph
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments BoxMoments.Scaling BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ : ℝ}
  {T : Frozen k (Fin 2) γ δ} {W : Weights T}

structure Cone {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ : ℝ}
    {T : Frozen k (Fin 2) γ δ} (W : Weights T) extends Point k (Indices T) where
  lower : Dimension.number (image T) 0 ≤ toPoint.dim
  relation : ∀ P : MvPolynomial (Indices T) k, (∀ z ∈ image T, eval z P = 0) →
    aeval (toPoint.raw W.degree) P = 0

namespace Cone

variable (S : Cone W)

def digit (j : Fin 2) (i : Fin (T.d j)) := S.x (.inl ⟨j,i⟩)

def table (c : T.C) (a : Slot (T.m c)) := S.x (.inr ⟨c,a⟩)

def localPoint (c : T.C) : Point k (Slot (T.m c)) := { S.toPoint with x := S.table c }

theorem early (c : T.C) (a : Slot (T.m c)) (ha : a.2.val < T.l c) :
    S.table c a = 0 := by
  have h := S.relation (X (.inr ⟨c,a⟩)) (by
    rintro _ ⟨z,_,rfl⟩
    rw [eval_X]
    exact ite_eq_right (Nat.not_le.mpr ha))
  rw [aeval_X] at h
  apply Subtype.ext
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (pow_ne_zero _ S.value.nz))

theorem unscaled (c : T.C) (a : Slot (T.m c)) (ha : T.l c ≤ a.2.val) :
    S.raw W.degree (.inr ⟨c,a⟩) =
      read (algebraMap k S.K) (T.table c a.1 a.2.val)
        (fun i => S.raw W.degree (.inl ⟨a.1,i⟩)) := by
  let f := T.table c a.1 a.2.val
  let u (i : Fin (T.d a.1)) : MvPolynomial (Indices T) k := X (.inl ⟨a.1,i⟩)
  have h := S.relation (X (.inr ⟨c,a⟩) - read C f u) (by
    rintro _ ⟨z,_,rfl⟩
    rw [map_sub,eval_X,map_read,show (eval (tuple T z)).comp C = RingHom.id k from
      RingHom.ext fun i => eval_C i,read_id]
    have he : eval (tuple T z) ∘ u = eval z ∘ T.digits a.1 :=
      funext fun i => eval_X _
    rw [he]
    exact sub_eq_zero.mpr (ite_eq_left ha))
  rw [map_sub,aeval_X,sub_eq_zero] at h
  rw [h]
  exact map_read C (aeval (S.raw W.degree)).toRingHom f u |>.trans (by
    have he : (aeval (S.raw W.degree)).toRingHom.comp C = algebraMap k S.K :=
      RingHom.ext fun _ => aeval_C _ _
    rw [he]
    congr 1
    exact funext fun _ => aeval_X _ _)

theorem linear (c : T.C) (a : Slot (T.m c)) (ha : T.l c ≤ a.2.val) :
    read (algebraMap k S.K) (T.table c a.1 a.2.val) (S.D.ring.subtype ∘ S.digit a.1) =
      S.r^(W.cap a.1-W.weight c a) * (S.table c a:S.K) := by
  have h := S.unscaled c a ha
  change (S.r^(W.weight c a))⁻¹ * (S.table c a:S.K) =
    read (algebraMap k S.K) (T.table c a.1 a.2.val)
      (fun i => (S.r^(W.cap a.1))⁻¹ * (S.D.ring.subtype ∘ S.digit a.1) i) at h
  rw [read_mul] at h
  rw [pow_sub₀ _ S.value.nz (show W.weight c a ≤ W.cap a.1 from min_le_right _ _),
    mul_assoc,h,mul_inv_cancel_left₀ (pow_ne_zero _ S.value.nz)]

end Cone

end BeyondBox.PlaneGlobal
