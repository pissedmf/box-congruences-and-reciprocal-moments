module

public import BeyondBox.ExpansionReduction.Base
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Polynomial restrictions to coordinate lines and planes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open Function

variable {ι K : Type*} [Field K] [DecidableEq ι]
variable {F : MvPolynomial ι K} {v : ι → K} {i j : ι} {d : ℕ}

/-- Restriction of a polynomial to one coordinate, leaving a formal variable. -/
def axis (F : MvPolynomial ι K) (v : ι → K) (i : ι) : K[X] :=
  MvPolynomial.eval₂Hom C (fun l => if l=i then X else C (v l)) F

/-- The outer variable occupies index i, the coefficient variable index j. -/
def plane (F : MvPolynomial ι K) (v : ι → K) (i j : ι) : K[X][Y] :=
  MvPolynomial.eval₂Hom (C.comp C)
    (fun l => if l=i then X else if l=j then C X else C (C (v l))) F

lemma axis_eval (F : MvPolynomial ι K) (v : ι → K) (i : ι) (x : K) :
    (axis F v i).eval x = MvPolynomial.eval (update v i x) F := by
  rw [axis, ← coe_evalRingHom, MvPolynomial.map_eval₂Hom]
  have hh : (evalRingHom x).comp C = RingHom.id K := by ext x; simp
  rw [hh]
  refine MvPolynomial.eval₂Hom_congr rfl ?_ rfl
  funext l
  by_cases h : l = i <;> simp [h]

lemma axis_self (F : MvPolynomial ι K) (v : ι → K) (i : ι) :
    (axis F v i).eval (v i) = MvPolynomial.eval v F := by
  rw [axis_eval, update_eq_self]

lemma axis_update (F : MvPolynomial ι K) (v : ι → K) (i : ι) (x : K) :
    axis F (update v i x) i = axis F v i := by
  refine MvPolynomial.eval₂Hom_congr rfl ?_ rfl
  funext l
  by_cases h : l = i <;> simp [h]

lemma plane_section (hi : i ≠ j) (F : MvPolynomial ι K) (v : ι → K) (y : K) :
    sectionAt (plane F v i j) y = axis F (update v j y) i := by
  rw [sectionAt, plane, ← coe_mapRingHom, MvPolynomial.map_eval₂Hom]
  have hh : (mapRingHom (evalRingHom y)).comp (C.comp C) = C := by ext; simp
  rw [hh]
  refine MvPolynomial.eval₂Hom_congr rfl ?_ rfl
  funext l
  by_cases h : l = i
  · simp [h]
  by_cases h' : l = j <;> simp [h, h', hi.symm]

lemma plane_value (hi : i ≠ j) (F : MvPolynomial ι K) (v : ι → K) (x y : K) :
    value (plane F v i j) x y = MvPolynomial.eval (update (update v j y) i x) F := by
  rw [← sectionAt_eval, plane_section hi, axis_eval]

lemma swap_plane (hi : i ≠ j) (F : MvPolynomial ι K) (v : ι → K) :
    Bivariate.swap (plane F v i j) = plane F v j i := by
  let σ := (Bivariate.swap (R := K)).toRingEquiv.toRingHom
  have hh : σ.comp (C.comp C) = C.comp C := by
    apply RingHom.ext
    intro x
    exact Bivariate.swap_C_C x
  change σ (plane F v i j) = _
  rw [plane, MvPolynomial.map_eval₂Hom, hh]
  refine MvPolynomial.eval₂Hom_congr rfl ?_ rfl
  funext l
  by_cases h : l = i
  · subst l
    simp only [ite_true, ite_eq_right hi]
    exact Bivariate.swap_Y
  by_cases h' : l = j
  · subst l
    simp only [ite_true, ite_eq_right hi.symm]
    exact Bivariate.swap_X
  simp only [ite_eq_right h, ite_eq_right h']
  exact Bivariate.swap_C_C _

omit [DecidableEq ι] in
lemma evaluation_degree {R : Type*} [CommRing R] (φ : K →+* R)
    (g : ι → R[X]) (hg : ∀ i, (g i).natDegree ≤ 1)
    (F : MvPolynomial ι K) : (MvPolynomial.eval₂Hom (C.comp φ) g F).natDegree ≤ F.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum F, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (natDegree_prod_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum]
  refine sum_le_sum fun i _ => natDegree_pow_le.trans ?_
  exact (Nat.mul_le_mul_left (m i) (hg i)).trans (Nat.mul_one _).le

lemma axis_degree (F : MvPolynomial ι K) (v : ι → K) (i : ι) :
    (axis F v i).natDegree ≤ F.totalDegree :=
  evaluation_degree (RingHom.id K) (fun l => if l=i then X else C (v l))
    (fun l => by split <;> simp) F

lemma plane_degree (F : MvPolynomial ι K) (v : ι → K) (i j : ι) :
    (plane F v i j).natDegree ≤ F.totalDegree :=
  evaluation_degree C (fun l => if l=i then X else if l=j then C X else C (C (v l)))
    (fun l => by split_ifs <;> simp) F

lemma plane_box (h : F.totalDegree ≤ d) (hi : i ≠ j) (v : ι → K) :
    BoxDeg (plane F v i j) d := by
  refine ⟨(plane_degree F v i j).trans h, ?_⟩
  rw [swap_plane hi]
  exact (plane_degree F v j i).trans h

end BeyondBox.ExpansionReduction
