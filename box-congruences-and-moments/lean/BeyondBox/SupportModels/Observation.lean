module

public import BeyondBox.SupportModels.Base
public import BoxMoments.MapSpaces.ClusterMaps

/-!
# Amplified sites and affine readings
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Sites

namespace Curve

open Systems MapSpaces Dimension Poles Deformations

variable {I : Type*} {Z ι J : Type*} [Fintype Z] [Fintype ι] [Fintype J]
  {Λ : Finset (ι → ℕ)} {K N r e : ℕ} {S : Source}
  {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ}
  {U : Original S Z I r} {D : S.α →₀ ℕ}
  {P : Selection U (Original.exponent S e)} {M : Universal P}

/-- The observed coordinates are a second table of rational functions on
the same curve. Only the digit table contributes a boundary cost. -/
structure Observed (U : Original S Z I r) (Λ : Finset (ι → ℕ)) where
  V : Original S Z ι r
  a : Entries Λ → Z
  h : Paths.Active V a
  curve : V.C = U.C
  param : V.z = U.z
  read : (Z → S.F) → (I → S.F) → (ι → S.F)
  initial : ∀ j, V.x j = read U.z (U.x j)

namespace Observed

variable (A : Observed U Λ) (D K N e)

abbrev site (D : S.α →₀ ℕ) (K N e : ℕ) (j : Fin r) :
    Clustered.Site S.k S.F S.α Λ K N := Paths.pulled A.h D K N e j

abbrev indices (j : Fin r) := Variables (U.lifted (Original.exponent S e) j).n

def packAt (j : Fin r) (x : I → S.F) :=
  pack ((U.lifted (Original.exponent S e) j).vector x)

def anchor (j : Fin r) := packAt (U := U) e j (fun i => U.x j i ^ Original.exponent S e)

theorem total (D : S.α →₀ ℕ) (K N e : ℕ) (j : Fin r) :
    (A.site D K N e j).data.total = (Original.exponent S e:ℝ) * Poles.Curve.degree D := by
  change (∑ p, ((Original.exponent S e * D (marks D p):ℕ):ℝ)) = _
  rw [← Nat.cast_sum,← mul_sum,MapSpaces.total,Nat.cast_mul]

end Observed

end Curve

end Sites

section Reading

namespace Curve

open Systems MapSpaces Dimension Poles Deformations

section Algebra

variable {I Z ι J k F : Type*} [Fintype I] [Field k] [Field F] [Algebra k F]

structure Reading (Z I ι : Type*) where
  shift : ι → Z
  column : ι → I → Option Z

namespace Reading

variable (M : Reading Z I ι) (f : Z → F)

def entry (i : ι) (l : I) := (M.column i l).elim 0 f

def matrix (x : I → F) (i : ι) := ∑ l, x l * M.entry f i l

def apply (x : I → F) (i : ι) := M.matrix f x i + f (M.shift i)

def mul (k : Type*) [Field k] [Algebra k F] : (I → F) →ₗ[k] (ι → F) where
  toFun := M.matrix f
  map_add' x y := by funext i; simp [matrix,add_mul,sum_add_distrib]
  map_smul' r x := by funext i; simp [matrix,Algebra.smul_def,mul_sum,mul_assoc]

theorem affine (x y : I → F) :
    M.apply f y + M.matrix f (x - y) = M.apply f x := by
  funext i
  simp only [apply,matrix,Pi.add_apply,Pi.sub_apply,sub_mul,sum_sub_distrib]
  abel

theorem maps (x : I → F) (σ : F →+* F) :
    σ ∘ M.apply f x = M.apply (σ ∘ f) (σ ∘ x) := by
  funext i
  have he (l) : σ (M.entry f i l) = M.entry (σ ∘ f) i l := by
    unfold entry
    cases M.column i l <;> simp
  simp only [Function.comp_apply,apply,matrix,map_add,map_sum,map_mul,he]

end Reading

/-- Evaluating sections in the chosen pole bases is linear over the
constant field. -/
def values {I : Type*} {m : I → ℕ} (v : BasisData m F) :
    (Variables m → k) →ₗ[k] (I → F) where
  toFun x := value v (unpack x)
  map_add' x y := by
    funext i
    simp only [value,unpack,Pi.add_apply,map_add,add_mul,sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [value,unpack,Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,
      Algebra.smul_def,mul_sum,mul_assoc]

end Algebra

variable {I : Type*} {Z ι J : Type*} [Fintype I] {r : ℕ}
  {S : Source} {U : Original S Z I r} [Fintype ι] {Λ : Finset (ι → ℕ)}

/-- Matrices need no generic-rank hypothesis. Each observed coordinate
uses only its own block, and poles are enlarged only on the output side. -/
structure AffineChart (A : Observed U Λ) (b : ι → J) where
  R : Reading Z I ι
  read : A.read = R.apply
  group : I → J
  blocks : ∀ i l, group l ≠ b i → R.column i l = none
  poles : ∀ j i l z, R.column i l = some z → U.H j l + U.B z ≤ A.V.H j i

end Curve

end Reading

end BeyondBox.SupportModels
