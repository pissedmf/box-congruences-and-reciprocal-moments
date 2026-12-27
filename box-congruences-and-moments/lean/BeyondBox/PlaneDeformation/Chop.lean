module

public import BeyondBox.SupportModels.Marking

/-!
# Linear conditions on each coordinate block
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open MvPolynomial SupportModels
open BoxMoments.Dimension (Family)

variable {k : Type} [Field k] {D F : Type} [Fintype D]

namespace Kernel

variable (u : (D → k) →ₗ[k] (F → k))

abbrev dim := Module.finrank k (LinearMap.ker u)

def pack : (Fin (dim u) → k) →ₗ[k] (D → k) :=
  (LinearMap.ker u).subtype.comp (Module.finBasis k _).equivFun.symm.toLinearMap

theorem inj : Function.Injective (pack u) :=
  (LinearMap.ker u).subtype_injective.comp (Module.finBasis k _).equivFun.symm.injective

def extract : (D → k) →ₗ[k] (Fin (dim u) → k) :=
  ((pack u).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (inj u))).choose

theorem left (x) : extract u (pack u x) = x :=
  LinearMap.congr_fun ((pack u).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (inj u))).choose_spec x

theorem range (x) : u (pack u x) = 0 :=
  ((Module.finBasis k _).equivFun.symm x : LinearMap.ker u).property

theorem recover {x} (h : u x = 0) : pack u (extract u x) = x := by
  let v : LinearMap.ker u := ⟨x,h⟩
  have he : pack u ((Module.finBasis k _).equivFun v) = x := by
    change ((Module.finBasis k _).equivFun.symm ((Module.finBasis k _).equivFun v)).val = x
    rw [LinearEquiv.symm_apply_apply]
  conv_lhs => rw [← he,left]
  exact he

end Kernel

abbrev Index := Fin 2

/-- A polynomial reading of the moving digits, prior to imposing marks
or frozen coefficient equations. -/
structure Variables (A : Family k) (D : Index → Type) where
  P : ∀ i, D i → MvPolynomial (Fin A.vars) k
  origin : ∀ i a, eval A.origin (P i a) = 0
  finite : {z ∈ A.locus | ∀ i a, eval z (P i a) = 0}.Finite

namespace Variables

variable {A : Family k} {D R : Index → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (R i)]
  (Y : PlaneDeformation.Variables A D)
  (u : ∀ i, (D i → k) →ₗ[k] (R i → k))

def point (z : Fin A.vars → k) (i) := eval z ∘ Y.P i

def line (i) (f : (D i → k) →ₗ[k] k) := Marking.linear (Y.P i) 0 f

theorem read (z i f) : eval z (Y.line i f) = f (Y.point z i) := by
  simp only [line,Marking.read,sub_zero,point]

def constraint (t : Σ i, R i) := Y.line t.1 ((LinearMap.proj t.2).comp (u t.1))

omit [∀ i, Fintype (D i)] in
theorem zero (i) : Y.point A.origin i = 0 := funext (Y.origin i)

def cut := Marking.impose A (Y.constraint u) (fun t => by
  rw [constraint,read,zero,map_zero])

theorem satisfies {z : Fin A.vars → k} (hz : z ∈ (Y.cut u).locus) (i) : u i (Y.point z i) = 0 := by
  funext a
  have hc := (Marking.imposed (show z ∈ (Y.cut u).locus from hz)).2 ⟨i,a⟩
  rw [constraint,read] at hc
  exact hc

def reduced (i) (a : Fin (Kernel.dim (u i))) :=
  Y.line i ((LinearMap.proj a).comp (Kernel.extract (u i)))

omit [∀ i, Fintype (R i)] in
theorem origin_reduced (i a) : eval A.origin (Y.reduced u i a) = 0 := by
  rw [reduced,read,zero,map_zero]

theorem lift {z : Fin A.vars → k} (hz : z ∈ (Y.cut u).locus) (i) :
    Kernel.pack (u i) (eval z ∘ Y.reduced u i) = Y.point z i := by
  have he : eval z ∘ Y.reduced u i = Kernel.extract (u i) (Y.point z i) := by
    funext a
    rw [Function.comp_apply,reduced,read]
    rfl
  rw [he,Kernel.recover _ (Y.satisfies u hz i)]

theorem finiteZero :
    {z ∈ (Y.cut u).locus | ∀ i a, eval z (Y.reduced u i a) = 0}.Finite := by
  apply Y.finite.subset
  rintro z ⟨hz,he⟩
  refine ⟨(Marking.imposed (show z ∈ (Y.cut u).locus from hz)).1,?_⟩
  intro i a
  have ht : eval z ∘ Y.reduced u i = 0 := funext (he i)
  change Y.point z i a = 0
  rw [← Y.lift u hz i,ht,map_zero]
  rfl

end Variables

end BeyondBox.PlaneDeformation
