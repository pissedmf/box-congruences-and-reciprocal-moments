module

public import BeyondBox.NewDiscriminant.Inertia
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# A concrete Kummer realization of the tame root chart
-/

@[expose] public section

noncomputable section

open Polynomial AdjoinRoot
open scoped Classical

namespace BeyondBox.NewDiscriminant.Kummer


variable {K : Type} [Field K] {m u : ℕ} {a : K}

open IsLocalRing

/-- The unit part has an m-th root in a henselian local ring with algebraically
closed residue field when the residue characteristic does not divide m. -/
theorem unit_root {R : Type} [CommRing R] [HenselianLocalRing R]
    [IsAlgClosed (ResidueField R)] (hm : 0 < m) (hunit : IsUnit (m : R)) (c : Rˣ) :
    ∃ b : Rˣ, b ^ m = c := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (residue R (c : R)) hm
  obtain ⟨x,hx⟩ := residue_surjective z
  have hr : residue R (x ^ m) = residue R (c : R) := by rw [map_pow,hx,hz]
  have hu : IsUnit x := by
    apply (isUnit_pow_iff hm.ne').mp
    rw [← residue_ne_zero_iff_isUnit,hr]
    exact (residue_ne_zero_iff_isUnit _).mpr c.isUnit
  let p : R[X] := X ^ m - C (c : R)
  have h₁ : p.eval x ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp only [p,eval_sub,eval_pow,eval_X,eval_C,map_sub,hr,sub_self]
  have h₂ : IsUnit (p.derivative.eval x) := by
    simpa only [p,derivative_sub,derivative_X_pow,derivative_C,sub_zero,
      eval_mul,eval_C,eval_pow,eval_X] using hunit.mul (hu.pow (m-1))
  obtain ⟨y,hy,_⟩ := HenselianLocalRing.exists_isRoot h₁ h₂
  have he : y ^ m = (c : R) := by simpa [p,IsRoot.def,sub_eq_zero] using hy
  have hyu : IsUnit y := (isUnit_pow_iff hm.ne').mp (by rw [he]; exact c.isUnit)
  refine ⟨hyu.unit,Units.ext ?_⟩
  simpa using he

/-- The standard root extension is a field by Eisenstein at the uniformizer
and Gauss's lemma over the integrally closed local ring. -/
theorem uniformizer {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra R K] [IsFractionRing R K] (I : Ideal R) (hI : I.IsPrime)
    {π : R} (hπ : π ∈ I) (hs : π ∉ I ^ 2) (hm : 0 < m) :
    Irreducible (X ^ m - C (algebraMap R K π)) := by
  have hmonic := monic_X_pow_sub_C π hm.ne'
  have hcoef (j : ℕ) (hj : j < m) :
      (X ^ m - C π).coeff j = -(C π).coeff j := by
    rw [coeff_sub,coeff_X_pow,ite_eq_right hj.ne,zero_sub]
  have he : (X ^ m - C π).IsEisensteinAt I := by
    refine hmonic.isEisensteinAt_of_mem_of_notMem hI.ne_top ?_ ?_
    · intro j hj
      rw [natDegree_X_pow_sub_C] at hj
      rw [hcoef j hj,coeff_C]
      apply I.neg_mem
      split
      · exact hπ
      exact I.zero_mem
    · rw [hcoef 0 hm,coeff_C_zero]
      intro h
      exact hs (by simpa only [neg_neg] using (I ^ 2).neg_mem h)
  have hi := he.irreducible hI hmonic.isPrimitive (by rwa [natDegree_X_pow_sub_C])
  have hmap := (hmonic.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hi
  rwa [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] at hmap

/-- Adjoin an m-th root of the uniformizer a. -/
abbrev Radical (m : ℕ) (a : K) := AdjoinRoot (X ^ m - C a)

/-- Here b is an m-th root of the unit part in the strict henselisation. -/
def sectionRoot (a b : K) (m u : ℕ) : Radical m a :=
  algebraMap K (Radical m a) b * root (X ^ m - C a) ^ u

theorem sectionRoot_pow (a b : K) (m u : ℕ) :
    sectionRoot a b m u ^ m = algebraMap K (Radical m a) (b ^ m * a ^ u) := by
  rw [sectionRoot,mul_pow,pow_right_comm (root _),root_X_pow_sub_C_pow,map_mul,map_pow,map_pow]
  rfl

/-- The generator on the standard ramified extension acts with the u-th
power on a section of valuation u. -/
theorem action (a b : K) (ξ : rootsOfUnity m K) (u : ℕ) :
    autAdjoinRootXPowSubC m a ξ (sectionRoot a b m u) =
      algebraMap K (Radical m a) (((ξ ^ u : rootsOfUnity m K) : Kˣ) : K) * sectionRoot a b m u := by
  rw [sectionRoot,map_mul,AlgEquiv.commutes,map_pow,autAdjoinRootXPowSubC_root,
    Algebra.smul_def,mul_pow]
  change _ = algebraMap K (Radical m a) (((ξ : Kˣ) : K) ^ u) * _
  rw [map_pow]
  ac_rfl

/-- A section of exact order u, expressed as a unit times a power of a,
admits a root on which every root-of-unity automorphism acts by exponent u. -/
theorem section_action {R : Type} [CommRing R] [HenselianLocalRing R]
    [IsAlgClosed (ResidueField R)] (φ : R →+* K) (c : Rˣ) (a : K)
    (hm : 0 < m) (hunit : IsUnit (m : R)) (u : ℕ) :
    ∃ y : Radical m a,
      y ^ m = algebraMap K (Radical m a) (φ (c : R) * a ^ u) ∧
      ∀ ξ : rootsOfUnity m K, autAdjoinRootXPowSubC m a ξ y =
        algebraMap K (Radical m a) (((ξ ^ u : rootsOfUnity m K) : Kˣ) : K) * y := by
  obtain ⟨b,hb⟩ := unit_root hm hunit c
  refine ⟨sectionRoot a (φ (b : R)) m u,?_,fun ξ => action _ _ ξ _⟩
  rw [sectionRoot_pow,← map_pow,← hb]
  rfl

variable {G : Type} [Group G] {s : ℕ}

/-- From the split sheet action, the ratio observed at the specialized
root and the tame local degrees, construct the chart used by the global
comparison. No prior identification of that ratio with ξ ^ u is needed. -/
def chart [Fact (Irreducible (X ^ m - C a))] (hm : 0 < m) (ha : a ≠ 0)
    (b : Kˣ) (ξ η : rootsOfUnity m K) (sheets : rootsOfUnity m K →* (Fin s → G))
    (hη : autAdjoinRootXPowSubC m a ξ (sectionRoot a b m u) =
      algebraMap K (Radical m a) ((η : Kˣ) : K) * sectionRoot a b m u)
    (ind : G → ℕ) (v : Fin s → ℕ)
    (hd : ∀ j, TameDegrees (v j) (ind (sheets η j))) :
    RootChart ind (sheets ξ) u v where
  H := rootsOfUnity m K
  K := Radical m a
  scalar := (Units.map (algebraMap K (Radical m a)).toMonoidHom).comp (rootsOfUnity m K).subtype
  sheets := sheets
  ξ := ξ
  geometric := rfl
  t := Units.mk0 (root _) (root_X_pow_sub_C_ne_zero' hm ha)
  unit := Units.map (algebraMap K (Radical m a)).toMonoidHom b
  gen := Units.map (autAdjoinRootXPowSubC m a ξ).toAlgHom.toMonoidHom
  action := by
    apply Units.ext
    exact (autAdjoinRootXPowSubC_root a ξ).trans (Algebra.smul_def _ _)
  fixed := by
    apply Units.ext
    exact (autAdjoinRootXPowSubC m a ξ).commutes _
  inertia := sheets η
  split := by
    intro z hz
    have he : autAdjoinRootXPowSubC m a ξ (sectionRoot a b m u) =
        algebraMap K (Radical m a) ((z : Kˣ) : K) * sectionRoot a b m u :=
      congrArg Units.val hz
    have hn : sectionRoot a b m u ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff _ (algebraMap K (Radical m a)).injective).mpr b.ne_zero)
        (pow_ne_zero _ (root_X_pow_sub_C_ne_zero' hm ha))
    have hze : z = η := Subtype.ext (Units.ext
      ((algebraMap K (Radical m a)).injective (mul_right_cancel₀ hn (he.symm.trans hη))))
    exact congrArg sheets hze
  different := hd

end BeyondBox.NewDiscriminant.Kummer
