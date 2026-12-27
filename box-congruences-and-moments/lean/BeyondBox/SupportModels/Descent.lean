module

public import BeyondBox.SupportModels.Average
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rational specialization of fixed subspaces
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open Matrix Module

/-- The invariant functions on the normal cover are fractions of
elements of the original chart ring. -/
structure FixedField (R F : Type) [CommRing R] [IsDomain R] [Field F]
    (group : Set (F ≃+* F)) where
  f : R →+* F
  faithful : Function.Injective f
  fractions : ∀ x : F, (∀ γ ∈ group, γ x = x) →
    ∃ a b : R, b ≠ 0 ∧ f b * x = f a

/-- The function field of the simultaneous normal cover. The group
may include other symmetries in addition to the relative Galois group. -/
structure NormalData (R F : Type) [CommRing R] [IsDomain R] [Field F]
    (group : Set (F ≃+* F)) where
  [extension : Algebra (FractionRing R) F]
  [normal : IsGalois (FractionRing R) F]
  acts : ∀ γ : F ≃ₐ[FractionRing R] F, γ.toRingEquiv ∈ group

def NormalData.descends {R F : Type} [CommRing R] [IsDomain R] [Field F]
    {group : Set (F ≃+* F)} (D : NormalData R F group) :
    FixedField R F group := by
  letI := D.extension
  letI := D.normal
  let g := algebraMap R (FractionRing R)
  let f := algebraMap (FractionRing R) F
  have hg : Function.Injective g := IsFractionRing.injective _ _
  refine ⟨f.comp g,f.injective.comp hg,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := FractionRing R) x).mpr
    (fun γ => hx _ (D.acts γ))
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R y
  have hn := nonZeroDivisors.ne_zero hb
  refine ⟨a,b,hn,?_⟩
  change f (g b) * x = f (g a)
  have he : f (g a / g b) = x := hy
  rw [← he,← map_mul,mul_div_cancel₀ _ ((map_ne_zero_iff g hg).mpr hn)]

namespace FixedField

variable {R F I : Type} [CommRing R] [IsDomain R] [Field F] [Fintype I]
  {group : Set (F ≃+* F)} (D : FixedField R F group) {U : Slope.Space F I}

def entries (U : Slope.Space F I) :=
  {x | x ∈ U ∧ ∀ i, ∃ a : R, D.f a = x i}

theorem span (h : Slope.Defined group U) :
    Submodule.span F (D.entries U) = U := by
  refine le_antisymm (Submodule.span_le.mpr fun _ h => h.1)
    (h.trans (Submodule.span_le.mpr ?_))
  rintro x ⟨hx,he⟩
  choose a b hb ha using fun i => D.fractions (x i) (fun γ hγ => congrFun (he γ hγ) i)
  let d := ∏ i, b i
  have hd : D.f d ≠ 0 :=
    (map_ne_zero_iff _ D.faithful).mpr (prod_ne_zero_iff.mpr fun i _ => hb i)
  apply (Submodule.smul_mem_iff _ hd).mp
  apply Submodule.subset_span
  refine ⟨U.smul_mem _ hx,fun i => ?_⟩
  obtain ⟨c,hc⟩ : b i ∣ d := dvd_prod_of_mem b (mem_univ i)
  refine ⟨c * a i,?_⟩
  rw [map_mul,← ha,Pi.smul_apply,smul_eq_mul,hc,map_mul]
  ac_rfl

def space {k : ℕ} (A : Matrix I (Fin k) R) :=
  Submodule.span F (Set.range (A.map D.f).col)

theorem minor {k : ℕ} {A : Matrix I (Fin k) F} (h : LinearIndependent F A.col) :
    ∃ w : Fin k ↪ I, (A.submatrix w id).det ≠ 0 := by
  obtain ⟨κ,g,hg,hspan,hi⟩ := exists_linearIndependent' F A.row
  let _ : Fintype κ := Fintype.ofInjective g hg
  have hcard : Fintype.card (Fin k) = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp h,
      linearIndependent_iff_card_eq_finrank_span.mp hi,Set.finrank,Set.finrank,hspan,
      finrank_span_range_row,finrank_span_range_col]
  let e := Fintype.equivOfCardEq hcard
  let w : Fin k ↪ I := ⟨g ∘ e,hg.comp e.injective⟩
  have hr : LinearIndependent F (A.submatrix w id).row := hi.comp e e.injective
  exact ⟨w,((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hr)).ne_zero⟩

theorem basis (h : Slope.Defined group U) :
    ∃ k : ℕ, ∃ A : Matrix I (Fin k) R, U = D.space A ∧
      ∃ w : Fin k ↪ I, (A.submatrix w id).det ≠ 0 := by
  obtain ⟨x,hx,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq F (D.entries U)
  choose a ha using fun i j => (hx i).2 j
  let A := Matrix.of fun j i => a i j
  have he : (A.map D.f).col = x := funext fun i => funext fun j => ha i j
  refine ⟨_,A,?_,?_⟩
  · rw [space,he,hs,D.span h]
  rw [← he] at hi
  obtain ⟨w,hw⟩ := minor hi
  refine ⟨w,fun hz => hw ?_⟩
  change (D.f.mapMatrix (A.submatrix w id)).det = 0
  rw [← RingHom.map_det,hz,map_zero]

end FixedField

section Rational

variable {I κ : Type*} [Fintype κ] {S : Scale} {V : Fibre S I} {r : ℕ}
  {B : Base V} (G : B.Chart r κ)

theorem specialize {n k : ℕ} {A : Matrix (Fin n) (Fin k) G.M.R}
    {w : Fin k ↪ Fin n} (h : (A.submatrix w id).det ≠ 0) :
    ∀ᶠ z in ordinary G, LinearIndependent ℚ (A.map z.f.val).col := by
  refine ⟨_,h,fun z hz => ?_⟩
  let f : (Fin n → ℚ) →ₗ[ℚ] (Fin k → ℚ) := LinearMap.pi fun i => LinearMap.proj (w i)
  apply LinearIndependent.of_comp f
  change LinearIndependent ℚ (z.f.val.mapMatrix (A.submatrix w id)).col
  rw [linearIndependent_col_iff_isUnit,isUnit_iff_isUnit_det,← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr hz

end Rational

end BeyondBox.SupportModels
