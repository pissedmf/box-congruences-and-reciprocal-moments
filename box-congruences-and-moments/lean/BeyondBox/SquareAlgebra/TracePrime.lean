module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A trace criterion detecting a prime of the field discriminant
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Matrix Module

variable {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- A square-zero residue class has trace zero in the residue field. -/
theorem nil_trace_dvd (b : Basis ι ℤ A) (hp : p.Prime) {x : A} (h : (p : A) ∣ x ^ 2) :
    (p : ℤ) ∣ Algebra.trace ℤ A x := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have hzero : (p : Matrix ι ι (ZMod p)) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (Matrix ι ι (ZMod p))), ZMod.natCast_self, map_zero]
  have hm : IsNilpotent (φ.mapMatrix (Algebra.leftMulMatrix b x)) := by
    obtain ⟨y, hy⟩ := h
    refine ⟨2, ?_⟩
    rw [← map_pow, ← map_pow, hy, map_mul, map_natCast, map_mul, map_natCast, hzero, zero_mul]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Algebra.trace_eq_matrix_trace b]
  change φ _ = 0
  rw [AddMonoidHom.map_trace]
  exact (Matrix.isNilpotent_trace_of_isNilpotent hm).eq_zero

theorem ramified_criterion (b : Basis ι ℤ A) (hp : p.Prime) {x : A}
    (hs : (p : A) ∣ x ^ 2) (ht : ¬ (p : ℤ) ^ 2 ∣ Algebra.trace ℤ A (x ^ 2)) :
    (p : ℤ) ∣ Algebra.discr ℤ b := by
  by_contra h
  let M := Algebra.traceMatrix ℤ b
  have htr (i : ι) : (p : ℤ) ∣ Algebra.trace ℤ A (x * b i) := by
    apply nil_trace_dvd b hp
    rw [mul_pow]
    exact dvd_mul_of_dvd_left hs _
  choose t ht' using htr
  have hM : M *ᵥ b.equivFun x = (p : ℤ) • t := by
    unfold M
    rw [Algebra.traceMatrix_of_basis_mulVec]
    exact funext ht'
  have hdet : M.det • b.equivFun x = (p : ℤ) • (M.adjugate *ᵥ t) := by
    rw [← mulVec_smul, ← hM, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hv (i : ι) : (p : ℤ) ∣ b.equivFun x i := by
    have hv' : (p : ℤ) ∣ M.det * b.equivFun x i :=
      ⟨(M.adjugate *ᵥ t) i, congrFun hdet i⟩
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hv').resolve_left h
  choose z hz using hv
  have hx : x = (p : A) * b.equivFun.symm z := by
    have he : b.equivFun x = (p : ℤ) • z := funext hz
    have hz' := congrArg b.equivFun.symm he
    rw [LinearEquiv.symm_apply_apply, map_smul, zsmul_eq_mul, Int.cast_natCast] at hz'
    exact hz'
  apply ht
  rw [hx, mul_pow, ← Nat.cast_pow (α := A), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  exact dvd_mul_right _ _

end BeyondBox.SquareAlgebra
