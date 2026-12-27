module

public import BeyondBox.SupportModels.Columns
public import BoxMoments.MapSpaces.Conditions

/-!
# Ordinary mark equations and constrained motion
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Mark

namespace Marking

open Dimension MvPolynomial Deformations Contact

variable {k : Type} [Field k] {I T : Type*} [Fintype I] [Fintype T]

def impose (A : Dimension.Family k) (f : T → MvPolynomial (Fin A.vars) k)
    (hf : ∀ i, eval A.origin (f i) = 0) : Dimension.Family k where
  vars := A.vars
  ideal := A.ideal
  origin := A.origin
  through := A.through
  count := Fintype.card (Fin A.count ⊕ T)
  equations := Sum.elim A.equations f ∘ (Fintype.equivFin _).symm
  fixed i := by
    obtain ⟨j,rfl⟩ := (Fintype.equivFin (Fin A.count ⊕ T)).surjective i
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    cases j with
    | inl j => exact A.fixed j
    | inr j => exact hf j

theorem imposed {A : Dimension.Family k} {f : T → MvPolynomial (Fin A.vars) k}
    {hf : ∀ i, eval A.origin (f i) = 0} {x : Fin A.vars → k}
    (h : x ∈ (impose A f hf).locus) :
    x ∈ A.locus ∧ ∀ i, eval x (f i) = 0 := by
  have he (i : Fin A.count ⊕ T) : eval x (Sum.elim A.equations f i) = 0 := by
    have hh := h.2 (Fintype.equivFin _ i)
    simp only [impose,Function.comp_apply,Equiv.symm_apply_apply] at hh
    exact hh
  exact ⟨⟨h.1,fun i => he (.inl i)⟩,fun i => he (.inr i)⟩

def linear {σ : Type*} (P : I → MvPolynomial σ k) (a : I → k)
    (u : (I → k) →ₗ[k] k) :=
  ∑ i, (P i - C (a i)) * C (u (Pi.single i 1))

theorem read {σ : Type*} (P : I → MvPolynomial σ k) (a : I → k)
    (u : (I → k) →ₗ[k] k) (x : σ → k) :
    eval x (linear P a u) = u (eval x ∘ P - a) := by
  simp only [linear,map_sum,_root_.map_mul,map_sub,eval_C]
  rw [← map_sub u]
  exact Contact.combination u (eval x ∘ P - a)

variable {F α ι J : Type*} [Field F] [Algebra k F] [Fintype ι] [Fintype J]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ}
  {S : Clustered.Site k F α Λ K N}

abbrev Marks (n : J → ℕ) (μ : J → ℝ) :=
  Σ j, Fin (n j) × Fin (marks (μ j))

/-- Marked digit sections are represented inside the full space of digit
sections. The ambient linear projection is computed with the fixed matrices. -/
structure Block (S : Clustered.Site k F α Λ K N) (b : ι → J) (θ μ : J → ℝ)
    (n : J → ℕ) (I : Type*) where
  split : Modification.Split S b n θ μ (S.data.residual N)
  embed : split.marked.Digits →ₗ[k] (I → k)
  mark : (I → k) →ₗ[k] (Marks n μ → k)
  project : (I → k) →ₗ[k] (Variables S.n → k)
  basis : ∀ x, mark x = 0 → ∃ z, embed z = x
  restrict : ∀ z, project (embed z) = split.marked.project z

namespace Block

variable (B : Block S b θ μ n I)

abbrev A := B.split.marked

def extract (x : I → k) := if h : B.mark x = 0 then (B.basis x h).choose else 0

omit [Fintype I] in
theorem recover {x : I → k} (h : B.mark x = 0) : B.embed (B.extract x) = x := by
  rw [extract,dite_eq_left h]
  exact (B.basis x h).choose_spec

def inside (a : I → k) := {x | S.initial + B.project (x - a) ∈ S.locus}

end Block

end Marking

end Mark

section Motion

namespace Marking

open Dimension MvPolynomial Deformations Contact

variable {k : Type} [Field k] {F α ι J : Type*} [Field F] [Algebra k F]
  [Fintype ι] [Fintype J] {Λ : Finset (ι → ℕ)} {K N r : ℕ}
  {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ} {S : Fin r → Clustered.Site k F α Λ K N}
  {I : Fin r → Type*} [∀ j, Fintype (I j)] {a : ∀ j, I j → k} {A : Dimension.Family k}
  (B : ∀ j, Block (S j) b θ μ n (I j))
  (P : Projection A (fun j => (B j).inside (a j)) a)

def equation (i : Fin r × Marks n μ) :=
  linear (P.coord i.1) (a i.1) ((LinearMap.proj i.2).comp (B i.1).mark)

def delta (x : Fin A.vars → k) (j : Fin r) := P.point x j - a j

omit [Fintype J] [∀ j, Fintype (I j)] in
theorem initial (j : Fin r) : delta B P A.origin j = 0 :=
  sub_eq_zero.mpr (congrFun P.origin j)

omit [Fintype J] in
theorem evaluate (x : Fin A.vars → k) (i : Fin r × Marks n μ) :
    eval x (equation B P i) = (B i.1).mark (delta B P x i.1) i.2 := by
  rw [equation,read]
  rfl

def marked := impose A (equation B P) (fun i => by
  rw [evaluate,initial,map_zero]
  rfl)

theorem vanishes {x : Fin A.vars → k} (hx : x ∈ (marked B P).locus) (j : Fin r) :
    (B j).mark (delta B P x j) = 0 := by
  funext i
  exact (evaluate B P x (j,i)).symm.trans ((imposed hx).2 (j,i))

def coord (j : Fin r) (i : Variables (S j).n) :=
  C ((S j).initial i) + linear (P.coord j) (a j) ((LinearMap.proj i).comp (B j).project)

omit [Fintype J] in
theorem evaluate_coord (x : Fin A.vars → k) (j) :
    eval x ∘ coord B P j = (S j).initial + (B j).project (delta B P x j) := by
  funext i
  rw [Function.comp_apply,coord,map_add,eval_C,read]
  rfl

omit [Fintype J] in
theorem origin (j) : eval A.origin ∘ coord B P j = (S j).initial := by
  rw [evaluate_coord,initial,map_zero,add_zero]

theorem tested (z : Fin A.vars → k) (hz : z ∈ (marked B P).locus) (j : Fin r) :
    eval z ∘ coord B P j ∈ (S j).locus := by
  rw [evaluate_coord]
  exact P.image z (imposed hz).1 j

theorem affine (z : Fin A.vars → k) (hz : z ∈ (marked B P).locus) (j : Fin r) :
    eval z ∘ Normalization.center A.origin (coord B P j) =
      (B j).A.project ((B j).extract (delta B P z j)) := by
  change _ = (B j).split.marked.project _
  rw [← (B j).restrict,(B j).recover (vanishes B P hz j)]
  funext i
  have h := congrFun (evaluate_coord B P z j) i
  have he := congrFun (origin B P j) i
  simp only [Function.comp_apply,Pi.add_apply] at h he
  rw [Function.comp_apply,Normalization.center,map_sub,eval_C,h,he,add_sub_cancel_left]

theorem finite :
    {z ∈ (marked B P).locus | ∀ j, (B j).extract (delta B P z j) = 0}.Finite := by
  apply (P.fibres a).subset
  rintro z ⟨hz,he⟩
  refine ⟨(imposed hz).1,?_⟩
  funext j
  apply sub_eq_zero.mp
  change delta B P z j = 0
  rw [← (B j).recover (vanishes B P hz j),he,map_zero]

set_option maxHeartbeats 500000 in
def motion : Motion S b θ μ where
  D := marked B P
  A := fun j => (B j).A
  δ j z := (B j).extract (delta (A := A) B P z j)
  coord := coord (A := A) B P
  origin := origin (A := A) B P
  test := tested (A := A) B P
  affine := affine (A := A) B P
  finite := finite (A := A) B P

theorem count (r : ℕ) (n : J → ℕ) (μ : J → ℝ) :
    (Fintype.card (Fin r × Marks n μ):ℝ) =
      r * ∑ j, (n j:ℝ)*marks (μ j) := by
  simp [Marks,Fintype.card_sigma]

theorem charges :
    ((motion B P).D.count:ℝ) =
      A.count + r * ∑ j, (n j:ℝ)*marks (μ j) := by
  change (Fintype.card (Fin A.count ⊕ (Fin r × Marks n μ)):ℝ) = _
  rw [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,count]

end Marking

end Motion

end BeyondBox.SupportModels
