module

public import BeyondBox.GranvilleCount.Separate
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable

/-!
# Integral Bézout controls from the resultant
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

def complexPoly (f : ℤ[X]) := f.map (Int.castRingHom ℂ)

variable {f : ℤ[X]}

theorem complexPoly_degree (f : ℤ[X]) : (complexPoly f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ)) f

def ComplexSimple (f : ℤ[X]) : Prop :=
  ∀ z : ℂ, (complexPoly f).eval z = 0 → (complexPoly f).derivative.eval z ≠ 0

theorem complex_simple (h : (complexPoly f).Separable) : ComplexSimple f := by
  intro z hz hd
  obtain ⟨a,b,h⟩ := h
  have he := congrArg (Polynomial.eval z) h
  simp [hz,hd] at he

theorem ComplexSimple.nonzero (h : ComplexSimple f) : complexPoly f ≠ 0 := by
  intro he
  exact h 0 (by rw [he, eval_zero]) (by rw [he, derivative_zero, eval_zero])

theorem ComplexSimple.source (h : ComplexSimple f) : f ≠ 0 := by
  intro he
  apply h.nonzero
  rw [he, complexPoly, Polynomial.map_zero]

theorem ComplexSimple.resultant (h : ComplexSimple f) :
    f.resultant f.derivative ≠ 0 := by
  let F := complexPoly f
  have hd : (F.derivative).natDegree = f.derivative.natDegree := by
    rw [show F = complexPoly f from rfl,complexPoly, derivative_map]
    exact complexPoly_degree f.derivative
  have hm : (f.resultant f.derivative : ℂ) = F.resultant F.derivative := by
    rw [show F = complexPoly f from rfl]
    change (Int.castRingHom ℂ) (f.resultant f.derivative) =
      (complexPoly f).resultant (complexPoly f).derivative
    rw [← resultant_map_map, ← derivative_map]
    change (complexPoly f).resultant (complexPoly f).derivative f.natDegree
      f.derivative.natDegree = _
    rw [← complexPoly_degree f, ← hd]
  have hprod (s : Multiset ℂ) (hs : ∀ z ∈ s, F.derivative.eval z ≠ 0) :
      (s.map F.derivative.eval).prod ≠ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact mul_ne_zero (hs a (by simp)) (ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))
  intro he
  rw [he, Int.cast_zero,
    resultant_eq_prod_eval F F.derivative _ le_rfl (IsAlgClosed.splits F)] at hm
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr h.nonzero))
    (hprod F.roots fun z hz ↦ h z (isRoot_of_mem_roots hz)) hm.symm

theorem ComplexSimple.certificate (h : ComplexSimple f) : Nonempty (Certificate f) := by
  by_cases hd : f.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero hd
    have hn : f.coeff 0 ≠ 0 := by intro he'; apply h.source; rw [he,he',map_zero]
    exact ⟨f.coeff 0,hn,1,0,by rw [mul_one,mul_zero,add_zero]; exact he⟩
  obtain ⟨a,b,-,-,he⟩ :=
    exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl (Or.inl hd)
  exact ⟨_,h.resultant,a,b,he⟩

end BeyondBox.GranvilleCount
