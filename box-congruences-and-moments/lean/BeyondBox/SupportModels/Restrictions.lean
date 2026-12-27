module

public import BeyondBox.SupportModels.Div
public import BeyondBox.SupportModels.Projection
public import BeyondBox.SupportModels.Words
public import BoxMoments.Pullbacks.Family

/-!
# The projected pole table and the combined generators
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Readings

open BeyondBox.BaseCase

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] {Λ : Finset (J → ℕ)}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {r K N : ℕ} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop}


namespace Restrict

open Relative Pullbacks

variable [Fintype J] {R : Resolution pairs G} {T : Coordinates R.B}
  {Y : Congruence.Ideals L B R T K N} {c : Sections.Dual R.B.dim}
  {Q : Pullbacks.Spread R T c} {θ μ : J → ℝ}

open Congruence

def slot (L : Layout ι W Λ) (B : Base V) (a : L.Slots D) :
    Relative.Base B.D (L.Slots D) := .inr a

def index (L : Layout ι W Λ) (B : Base V) (a : Systems.Entries L.Γ) :=
  slot L B (.inr (.inr a))

def expression (L : Layout ι W Λ) (B : Base V) :
    Curve.Reading (Relative.Base B.D (L.Slots D)) (Σ j, D j) ι where
  shift i := slot L B (.inr (.inl i))
  column i x := if h : x.1 = L.b i then some (slot L B (.inl ⟨i,h ▸ x.2⟩)) else none

variable (L Q)

def pole (j : Fin r) (i : ι) := Q.pull.eff (Orders.H L T j i)

theorem matrix (j : Fin r) (i : ι) (x : Σ j, D j) (z)
    (h : (expression L B).column i x = some z) : Q.U.H j x + Q.U.B z ≤ pole L Q j i := by
  rcases x with ⟨k,l⟩
  by_cases h' : k = L.b i
  · subst k
    simp [expression] at h
    subst z
    have ht := Q.pull.le (Orders.cost_le L T j i l)
    have h₁ : 0 ≤ T.H j ⟨L.b i,l⟩ := T.nonnegative _
    have h₂ : 0 ≤ T.Z (.inr (.inl ⟨i,l⟩)) := T.nonnegative _
    rw [Orders.cost,Q.pull.add h₁ h₂,Q.site,Q.shared] at ht
    exact ht
  simp [expression,h'] at h

theorem offset (j : Fin r) (i : ι) :
    Q.U.B ((expression L B).shift i) ≤ pole L Q j i := by
  have ht := Q.pull.le (Orders.shift_le L T j i)
  rw [Orders.shift,Q.shared] at ht
  exact ht

theorem bounded (j : Fin r) (i : ι) :
    Q.U.C.bounded (pole L Q j i) ((expression L B).apply Q.U.z (Q.U.x j) i) := by
  let M := MapSpaces.sections Q.U.C (pole L Q j i)
  apply M.add_mem
  · refine M.sum_mem fun x _ => ?_
    unfold Curve.Reading.entry
    cases h : (expression L B).column i x with
    | none => simp
    | some z =>
      exact MapSpaces.larger (matrix L Q j i x z h)
        (Curve.product (Q.U.bounded j x) (Q.U.base z))
  exact MapSpaces.larger (offset L Q j i) (Q.U.base _)

def labels (ι : Type*) [Fintype ι] (r : ℕ) := Fintype.equivFin (Fin r × ι)

def outputs : MapSpaces.Original Q.field (Relative.Base B.D (L.Slots D)) ι r where
  C := Q.U.C
  T := Q.U.T
  infinite := Q.U.infinite
  dim := Q.U.dim
  genus := Q.U.genus
  canonical := Q.U.canonical
  u := Fintype.card (Fin r × ι)
  boundary t := pole L Q ((labels ι r).symm t).1 ((labels ι r).symm t).2
  z := Q.U.z
  B := Q.U.B
  base := Q.U.base
  x j := (expression L B).apply Q.U.z (Q.U.x j)
  mult j i := Pi.single (labels ι r (j,i)) 1
  bounded j i := by
    rw [MapSpaces.combine,sum_eq_single_of_mem (labels ι r (j,i)) (mem_univ _)]
    · rw [Pi.single_eq_same,one_smul,Equiv.symm_apply_apply]
      exact bounded L Q j i
    intro t _ ht
    rw [Pi.single_eq_of_ne ht,zero_smul]

theorem output_pole (j i) : (outputs L Q).H j i = pole L Q j i := by
  change MapSpaces.combine (Pi.single (labels ι r (j,i)) 1)
    (fun t => pole L Q ((labels ι r).symm t).1 ((labels ι r).symm t).2) = _
  rw [MapSpaces.combine,sum_eq_single_of_mem (labels ι r (j,i)) (mem_univ _)]
  · rw [Pi.single_eq_same,one_smul,Equiv.symm_apply_apply]
  intro t _ ht
  rw [Pi.single_eq_of_ne ht,zero_smul]

end Restrict

end Readings

section Spelled

open BeyondBox.BaseCase

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] {Λ : Finset (J → ℕ)}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {r K N : ℕ} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop}


namespace Restrict

open Relative Pullbacks

variable [Fintype J] {R : Resolution pairs G} {T : Coordinates R.B}
  {Y : Congruence.Ideals L B R T K N} {c : Sections.Dual R.B.dim}
  {Q : Pullbacks.Spread R T c} {θ μ : J → ℝ}

variable (L Q)

def Active := ∀ j l, Cluster.value ((outputs L Q).z ∘ index L B) l ((outputs L Q).x j) ≠ 0

def orders (p : Q.field.α) (j : Fin r) (b : ↥(Witness.tests L.Γ K)) :=
  (Q.U.C.place p).v (Cluster.params ((outputs L Q).z ∘ index L B) ((outputs L Q).x j) b.val) +
    ↑((Relative.degree (Witness.tests L.Γ K):ℤ) * Q.pull.ord p (Congruence.Orders.poles L T))

variable {L Q}

structure Good (Y : Congruence.Ideals L B R T K N) (Q : Pullbacks.Spread R T c) : Prop where
  active : Active L Q
  ideal : ∀ p, Nonempty (Principal (Q.U.C.place p)
    (generators N (Q.pull.ord p Y.Z.F) (Q.pull.ord p (Congruence.Orders.poles L T))
      (orders L Q (K := K) p)) (Q.pull.ord p (Y.Z.F ⊓ Y.A.allowance K N)))

namespace Good

variable (h : Good Y Q)

def observation : Curve.Observed Q.U L.Γ where
  V := outputs L Q
  a := index L B
  h := ⟨L.window.down _ Y.A.anchor.property _ (fun _ => Nat.zero_le _),h.active⟩
  curve := rfl
  param := rfl
  read := (expression L B).apply
  initial _ := rfl

def affine : Curve.AffineChart h.observation L.b where
  R := expression L B
  read := rfl
  group := Sigma.fst
  blocks _ _ he := dite_eq_right he
  poles j i x z hz := by
    change _ ≤ (outputs L Q).H j i
    rw [output_pole]
    exact matrix L Q j i x z hz

open Congruence

theorem total_poles (p) :
    Q.pull.eff (Orders.poles L T) p =
      MapSpaces.Paths.poles (outputs L Q) (index L B) p := by
  let H := fun a : Fin r × ι => Orders.H L T a.1 a.2
  let Z := fun b : Systems.Entries L.Γ => Orders.coeff L T b
  have hH : ∀ i, 0 ≤ H i := fun _ => Orders.nonnegative L T _ _
  have hZ : ∀ i, 0 ≤ Z i := fun _ => T.nonnegative _
  change Q.pull.eff ((∑ i, H i) + ∑ i, Z i) p = _
  rw [Q.pull.add (sum_nonneg (fun i _ => hH i)) (sum_nonneg (fun i _ => hZ i)),
    Q.pull.sum _ H hH,Q.pull.sum _ Z hZ,add_apply,sum_apply,sum_apply]
  unfold MapSpaces.Paths.poles
  simp only [output_pole,H,Z,pole,Orders.coeff,Q.shared]
  rfl

theorem shift (p) (j) (b : ↥(Witness.tests L.Γ K)) :
    orders L Q p j b =
      (Q.U.C.place p).v (Cluster.params ((outputs L Q).z ∘ index L B) ((outputs L Q).x j) b.val) +
      ↑((Relative.degree (Witness.tests L.Γ K):ℤ) *
        MapSpaces.Paths.poles (outputs L Q) (index L B) p) := by
  rw [orders,← Q.pull.read (Orders.pos L T),total_poles]

end Good

end Restrict

end Spelled

end BeyondBox.SupportModels
