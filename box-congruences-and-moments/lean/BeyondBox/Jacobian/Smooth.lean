module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Extending first-order motions through a smooth algebra

A lift to the dual numbers is a derivation. This step uses the square-zero
lifting property directly and works without a finite presentation.
-/

@[expose] public section

noncomputable section

open TrivSqZeroExt Algebra
open scoped Classical

namespace BeyondBox.Jacobian

variable {R L : Type*} [CommRing R] [Field L] [Algebra R L]

def first (L : Type*) [Field L] : DualNumber L →+* L := (fstHom ℤ L L).toRingHom

theorem nilpotent_kernel (L : Type*) [Field L] :
    IsNilpotent (RingHom.ker (first L)) := by
  refine ⟨2,?_⟩
  refine (pow_two (RingHom.ker (first L))).trans ?_
  rw [Ideal.zero_eq_bot]
  apply eq_bot_iff.mpr
  rw [Ideal.mul_le]
  intro x hx y hy
  change fst x = 0 at hx
  change fst y = 0 at hy
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext
  · rw [fst_mul,hx,zero_mul,fst_zero]
  · rw [DualNumber.snd_mul,hx,hy,zero_mul,mul_zero,zero_add,snd_zero]

def from_dual (f : L →+* DualNumber L) (hf : ∀ x, fst (f x) = x) : Derivation ℤ L L where
  toLinearMap := ((sndHom L L).toAddMonoidHom.comp f.toAddMonoidHom).toIntLinearMap
  map_one_eq_zero' := by change snd (f 1) = 0; rw [map_one,snd_one]
  leibniz' x y := by
    change snd (f (x*y)) = x • snd (f y) + y • snd (f x)
    rw [map_mul,DualNumber.snd_mul,hf,hf,smul_eq_mul,smul_eq_mul,mul_comm y]

set_option backward.isDefEq.respectTransparency false in
theorem extend_motion [FormallySmooth R L] (c : R →+* DualNumber L)
    (hc : ∀ x, fst (c x) = algebraMap R L x) :
    ∃ D : Derivation ℤ L L, ∀ x, D (algebraMap R L x) = snd (c x) := by
  let : Algebra R (DualNumber L) := c.toAlgebra
  let g : DualNumber L →ₐ[R] L := { first L with commutes' := hc }
  have hg : Function.Surjective g := fun x => ⟨inl x,rfl⟩
  have hk : IsNilpotent (RingHom.ker (g : DualNumber L →+* L)) := nilpotent_kernel L
  let f := FormallySmooth.liftOfSurjective (AlgHom.id R L) g hg hk
  have hf (x : L) : fst (f x) = x :=
    FormallySmooth.liftOfSurjective_apply (AlgHom.id R L) g hg hk x
  refine ⟨from_dual f.toRingHom hf, fun x => ?_⟩
  change snd (f (algebraMap R L x)) = _
  rw [f.commutes]
  rfl

theorem smooth_field (K L : Type*) [Field K] [CharZero K] [Field L] [Algebra K L] :
    FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

open scoped IntermediateField.algebraAdjoinAdjoin nonZeroDivisors in
theorem smooth_adjoin {K : Type*} [Field K] [CharZero K] [Algebra K L] (s : Set L) :
    FormallySmooth (Algebra.adjoin K s) L := by
  have : FormallySmooth (Algebra.adjoin K s) (IntermediateField.adjoin K s) :=
    FormallySmooth.of_isLocalization (nonZeroDivisors _)
  have : FormallySmooth (IntermediateField.adjoin K s) L :=
    smooth_field _ _
  exact FormallySmooth.comp _ (IntermediateField.adjoin K s) _

end BeyondBox.Jacobian
