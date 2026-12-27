module

public import BeyondBox.SparseApplications.Lift

/-!
# Rational normalization with no finite poles
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Geometric

variable {ι K : Type*} [Field K] [IsAlgClosed K] {V : Set (ι → K)}

def value (f : ι → RatFunc K) (t : K) (j : ι) :=
  (f j).num.eval t / (f j).denom.eval t

/-- A rational chart of the normalization, with the one point at
infinity chosen as the pole of the parameter. -/
structure RationalChart (V : Set (ι → K)) where
  f : ι → RatFunc K
  regular : ∀ j t, (f j).denom.eval t ≠ 0
  image : ∀ t, value f t ∈ V
  A : MvPolynomial ι K
  B : MvPolynomial ι K
  nonzero : ∃ t, MvPolynomial.eval (value f t) B ≠ 0
  inverse : ∀ t, MvPolynomial.eval (value f t) A = t * MvPolynomial.eval (value f t) B

theorem RationalChart.affine (R : RationalChart V) : ∃ P, Path V P := by
  let P (i) := (R.f i).num * C ((R.f i).denom.coeff 0)⁻¹
  have hd (i) : (R.f i).denom.natDegree = 0 := by
    by_contra hn
    obtain ⟨t,ht⟩ := IsAlgClosed.eval_surjective hn 0
    exact R.regular i t ht
  have he (t) : atPoint P t = value R.f t := by
    funext i
    unfold atPoint P value
    rw [eval_mul,eval_C,div_eq_mul_inv]
    have h : (R.f i).denom.eval t = (R.f i).denom.coeff 0 :=
      (congrArg (eval t) (eq_C_of_natDegree_eq_zero (hd i))).trans eval_C
    rw [h]
  refine ⟨P,?_,fun t => by rw [he]; exact R.image t⟩
  by_contra hn
  have hc (t) : value R.f t = value R.f 0 := by
    rw [← he,← he]
    funext j
    have hh : (P j).natDegree = 0 := Nat.eq_zero_of_not_pos (fun h => hn ⟨j,h⟩)
    unfold atPoint
    rw [eq_C_of_natDegree_eq_zero hh,eval_C,eval_C]
  obtain ⟨t,ht⟩ := R.nonzero
  rw [hc t] at ht
  have h₀ := R.inverse 0
  have h₁ := R.inverse 1
  rw [zero_mul] at h₀
  rw [hc 1,one_mul,h₀] at h₁
  exact ht h₁.symm

theorem rational_iff (hV : Curve V) : (∃ f, Path V f) ↔ Nonempty (RationalChart V) := by
  constructor
  · intro h
    obtain ⟨P,hP,⟨A,B,hb,hab⟩,_⟩ := (classification hV).mp h
    let f (i) := algebraMap K[X] (RatFunc K) (P i)
    have he (t) : value f t = atPoint P t := by
      funext j
      simp [value,f,atPoint]
    refine ⟨⟨f,by simp [f],fun t => by rw [he]; exact hP.2 t,A,B,?_,?_⟩⟩
    · by_contra! h'
      apply hb
      apply Polynomial.funext
      intro t
      rw [evaluate,← he,h',eval_zero]
    intro t
    rw [he]
    exact hab t
  rintro ⟨R⟩
  exact R.affine

end Geometric

end BeyondBox.SparseApplications
