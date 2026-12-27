module

public import BeyondBox.PlaneGlobal.Generic
public import BeyondBox.PlaneGlobal.Collapse
public import BeyondBox.PlaneGlobal.Tail
public import BeyondBox.PlaneGlobal.Degree

/-!
# Local equations on the global graph and specialization from their generic component
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

/-- Only ordinary flat specialization and normalized horizontal components
are imported from algebraic geometry. -/
structure Geometry : Prop where
  flat : Flat
  components : Components

variable {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ ζ : ℝ} {d E L m b : ℕ}
  {T : Frozen k (Fin 2) γ δ} {W : Weights T}

def LocalData.equations (G : LocalData k d E b) (l m : ℕ) :
    Set (MvPolynomial (Slot m) k) :=
  {P | P ∈ G.system m ∨ ∃ a : Slot m, a.2.val < l ∧ P = X a}

theorem LocalData.bound (G : LocalData k d E b) (l m : ℕ) (hd : 0 < d) :
    ∀ P ∈ G.equations l m, P.totalDegree ≤ d := by
  rintro P (hp|⟨a,_,rfl⟩)
  · exact G.system_degree m P hp
  rw [totalDegree_X]
  exact hd

theorem create [IsAlgClosed k] (hf : Flat) (W : Weights T) : Nonempty (Cone W) := by
  obtain ⟨X⟩ := generic (image_zero T)
  obtain ⟨S,hs,hr⟩ := specialize hf X W.degree
  exact ⟨⟨S,hs,hr⟩⟩

namespace Cone

variable (S : Cone W) (U : PlaneGlobal.Original T d E L ζ)

theorem accepts (c : T.C) (P : MvPolynomial (Slot (T.m c)) k)
    (hp : P ∈ (U.data c).equations (T.l c) (T.m c)) :
    aeval ((S.localPoint c).raw (W.weight c)) P = 0 := by
  let f (a : Slot (T.m c)) : Indices T := .inr ⟨c,a⟩
  have h := S.relation (rename f P) (by
    rintro _ ⟨z,hz,rfl⟩
    rw [← aeval_eq_eval,aeval_rename,aeval_eq_eval]
    change eval (entry T z c) P = 0
    rcases hp with hp|⟨a,ha,rfl⟩
    · exact U.relations c z hz P hp
    rw [eval_X,entry,ite_eq_right (Nat.not_le.mpr ha)])
  rw [aeval_rename] at h
  exact h

theorem lift [IsAlgClosed k] (h : Components) (hd : 0 < d) (c : T.C) :
    ∃ B : Model k (Slot (T.m c)) d W.q,
      (∀ P ∈ (U.data c).equations (T.l c) (T.m c), aeval (B.raw (W.weight c)) P = 0) ∧
      Specializes k B.red (S.localPoint c).red := by
  let I := (U.data c).equations (T.l c) (T.m c)
  let J := spread (W.weight c) '' I
  have hj : ∀ f ∈ J, f.totalDegree ≤ d := by
    rintro _ ⟨P,hp,rfl⟩
    exact (spread_degree _ _).trans ((U.data c).bound _ _ hd P hp)
  have hS : ∀ f ∈ J, (S.localPoint c).solves f := by
    rintro _ ⟨P,hp,rfl⟩
    exact ((S.localPoint c).scaled _ P).mpr (S.accepts U c P hp)
  obtain ⟨B,hB,he⟩ := h k _ d W.q hd W.pos J hj (S.localPoint c) hS
  exact ⟨B,fun P hp => (B.scaled _ P).mp (hB _ ⟨P,hp,rfl⟩),he⟩

end Cone

end BeyondBox.PlaneGlobal
