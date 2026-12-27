module

public import BeyondBox.SupportModels.MotionData

/-!
# Tangent estimates and recovery on the original digit chart
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Numerics

namespace Marking

open Deformations Contact

variable {k : Type} [Field k] {P : Profile} {e f r : ℕ} {A : Chart k P e f}
  {ι J : Type*} [Fintype ι] [Fintype J] {Λ : Finset (ι → ℕ)}
  {b : ι → J} {n : J → ℕ} {μ θ : J → ℝ} {K N s : ℕ} {δ : ℝ}

def overhead (P : Profile) := |(P.dim:ℝ) * (1-P.genus)| + P.b

theorem tangent (T : Tangent A) :
    -((e:ℝ) * P.canonical) - overhead P ≤ ((T.h0 - T.h1:ℕ):ℝ) := by
  have h₁ : (T.h0:ℝ) - T.h1 = -(e:ℝ) * P.canonical + P.dim * (1 - (P.genus:ℝ)) := by
    exact_mod_cast T.riemannRoch
  have h₂ : (T.h0:ℝ) ≤ ((T.h0-T.h1:ℕ):ℝ) + T.h1 := by
    exact_mod_cast (show T.h0 ≤ T.h0-T.h1+T.h1 by omega)
  unfold overhead
  linarith only [h₁,h₂,neg_abs_le ((P.dim:ℝ)*(1-P.genus)),Nat.cast_nonneg (α := ℝ) P.b]

theorem dimension (T : Tangent A) :
    ((T.h0 - T.h1:ℕ):ℕ∞) ≤ A.family.dimension := by
  have hh := T.obstruction
  generalize A.family.dimension = d at hh ⊢
  rcases eq_or_ne d ⊤ with hd|hd
  · rw [hd]; exact le_top
  obtain ⟨m,rfl⟩ := ENat.ne_top_iff_exists.mp hd
  rw [← Nat.cast_add,ENat.natCast_le_natCast] at hh
  rw [ENat.natCast_le_natCast]
  omega

/-- Data of a map chart before imposing ordinary marks. -/
structure Amplified (Λ : Finset (ι → ℕ)) (b : ι → J) (θ μ : J → ℝ)
    (K N r : ℕ) (n : J → ℕ) (P : Profile) (e f s : ℕ) where
  k : Type
  F : Type
  α : Type
  [field : Field k]
  [closed : IsAlgClosed k]
  [functionField : Field F]
  [algebra : Algebra k F]
  A : Chart k P e (e*f)
  T : Tangent A
  S : Fin r → Clustered.Site k F α Λ K N
  I : Fin r → Type*
  [finite : ∀ j, Fintype (I j)]
  a : ∀ j, I j → k
  B : ∀ j, Block (S j) b θ μ n (I j)
  projection : Dimension.Projection A.family (fun j => (B j).inside (a j)) a
  support : ∀ j, (S j).s ≤ s
  total : ∀ j, (S j).data.total = (e:ℝ)*f

attribute [instance] Amplified.field Amplified.closed Amplified.functionField Amplified.algebra
  Amplified.finite

namespace Amplified

variable (M : Amplified Λ b θ μ K N r n P e f s)

def data : HomData (motion M.B M.projection) n
    ((e:ℝ)*P.canonical) (e * ∑ i, (P.boundary i:ℝ)) (e * ∑ i, (P.base i:ℝ))
    ((e:ℝ)*f) (overhead P) s where
  d := M.T.h0 - M.T.h1
  tangent := tangent M.T
  localDimension := dimension M.T
  equations := by
    rw [charges,M.A.charges,Nat.cast_mul,overhead]
    linarith only [abs_nonneg ((P.dim:ℝ)*(1-P.genus))]
  support := M.support
  total := M.total

def fibre (δ : ℝ) : Contact.Fibre Λ b θ K N r n δ
    (P.degree + (1 + r*(Fintype.card ι:ℝ)*δ)*f) (e:ℝ) μ (overhead P) s where
  k := M.k
  F := M.F
  α := M.α
  S := M.S
  T := motion M.B M.projection
  K₀ := (e:ℝ)*P.canonical
  D₀ := e * ∑ i, (P.boundary i:ℝ)
  B₀ := e * ∑ i, (P.base i:ℝ)
  F₀ := (e:ℝ)*f
  main := by unfold Profile.degree; ring
  H := M.data

end Amplified

end Marking

end Numerics

section Amplify

namespace Curve

open Systems MapSpaces Dimension Poles Deformations

variable {I : Type*} {Z ι J : Type*} [Fintype Z] [Fintype ι] [Fintype J]
  {Λ : Finset (ι → ℕ)} {K N r e : ℕ} {S : Source}
  {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ}
  {U : Original S Z I r} {D : S.α →₀ ℕ}
  {P : Selection U (Original.exponent S e)} {M : Universal P}

namespace Observed

variable [Fintype I] {A : Observed U Λ} (B : M.Pull D)
  (E : A.Evaluation D K N e b θ μ n) (h : Divides B A)

omit [Fintype J] in
include h E in
theorem projection :
    Nonempty (Projection B.cut.chart.family
      (fun j => (E.B j).inside (anchor (U := U) e j)) (anchor (U := U) e)) := by
  let W := U.lifted (Original.exponent S e)
  let V := fun j => (E.B j).inside (anchor (U := U) e j)
  have hI : (fun j => pack ((W j).vector (B.result.x M.A.origin j))) =
      anchor (U := U) e :=
    funext fun j => congrArg (fun x => pack ((W j).vector x)) (Universal.Pull.initial M j)
  have H := (B.result.recovery W V (image B E h)).project
  exact Eq.mp (congrArg (fun t => Nonempty (Projection B.cut.chart.family V t)) hI) H

def amplified (E : A.Evaluation D K N e b θ μ n) (h : Divides B A) :
    Marking.Amplified Λ b θ μ K N r n U.profile
      (Original.exponent S e) (Poles.Curve.degree D) D.support.card where
  k := S.k
  F := S.F
  α := S.α
  field := S.scalars
  closed := S.closed
  functionField := S.functions
  algebra := S.extension
  A := B.cut.chart
  T := B.tangent
  S := A.site D K N e
  I := indices (U := U) e
  a := anchor (U := U) e
  B := E.B
  projection := Classical.choice (projection B E h)
  support _ := le_rfl
  total := A.total D K N e

end Observed

end Curve

end Amplify

end BeyondBox.SupportModels
