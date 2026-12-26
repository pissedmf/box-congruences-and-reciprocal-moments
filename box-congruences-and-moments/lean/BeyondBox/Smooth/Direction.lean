module

public import BoxMoments.Polynomial.Moving
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The top coefficient in a polynomial substitution
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {ι F : Type*} [Field F] {G : MvPolynomial ι F} {f : ι → F[X]} {a d : ℕ}

theorem degree_mono (h : ∀ i, (f i).natDegree ≤ a) (e : ι →₀ ℕ) (r : F) :
    (MvPolynomial.aeval f (MvPolynomial.monomial e r)).natDegree ≤ e.degree * a := by
  rw [MvPolynomial.aeval_monomial,algebraMap_eq]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add,Finsupp.prod,Finsupp.degree_apply,sum_mul]
  exact (natDegree_prod_le _ _).trans (sum_le_sum fun i _ =>
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (h i)))

theorem coeff_mono (h : ∀ i, (f i).natDegree ≤ a) (e : ι →₀ ℕ) (r : F) :
    (MvPolynomial.aeval f (MvPolynomial.monomial e r)).coeff (e.degree * a) =
    MvPolynomial.eval (fun i => (f i).coeff a) (MvPolynomial.monomial e r) := by
  rw [MvPolynomial.aeval_monomial,algebraMap_eq,coeff_C_mul,MvPolynomial.eval_monomial,
    Finsupp.prod,Finsupp.prod,Finsupp.degree_apply,sum_mul,
    BoxMoments.Grid.coeff_prod _ _ (fun i => e i * a) (fun i _ =>
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ (h i)))]
  exact congrArg (r * ·) (prod_congr rfl fun i _ => coeff_pow_of_natDegree_le (h i))

theorem degree_subst (h : ∀ i, (f i).natDegree ≤ a) (hd : G.totalDegree ≤ d) :
    (MvPolynomial.aeval f G).natDegree ≤ d * a := by
  rw [G.as_sum,map_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun e he =>
    (degree_mono h e _).trans (Nat.mul_le_mul_right _ ((MvPolynomial.le_totalDegree he).trans hd))

theorem direction (ha : 0 < a) (h : ∀ i, (f i).natDegree ≤ a) (hd : G.totalDegree ≤ d) :
    (MvPolynomial.aeval f G).coeff (d * a) =
    MvPolynomial.eval (fun i => (f i).coeff a) (MvPolynomial.homogeneousComponent d G) := by
  conv => lhs; rw [G.as_sum,map_sum,finsetSum_coeff]
  rw [MvPolynomial.homogeneousComponent_apply,map_sum,sum_filter]
  refine sum_congr rfl fun e he => ?_
  have hl : e.degree ≤ d := (MvPolynomial.le_totalDegree he).trans hd
  split_ifs with h'
  · rw [← h',coeff_mono h]
  · exact coeff_eq_zero_of_natDegree_lt
      ((degree_mono h _ _).trans_lt (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hl h') ha))

open MvPolynomial

theorem diff_le (hd : G.totalDegree ≤ d) (i : ι) :
    (pderiv i G).totalDegree ≤ d-1 := by
  refine Finset.sup_le fun e he => ?_
  have ht := mem_support_iff.mp he
  rw [coeff_pderiv] at ht
  have hg : (e + Finsupp.single i 1).degree ≤ d :=
    (le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ht))).trans hd
  rw [map_add,Finsupp.degree_single] at hg
  exact Nat.le_sub_one_of_lt hg

theorem diff_part (i : ι) (hd : 0 < d) :
    homogeneousComponent (d-1) (pderiv i G) = pderiv i (homogeneousComponent d G) := by
  ext e
  rw [coeff_homogeneousComponent,coeff_pderiv,coeff_pderiv,coeff_homogeneousComponent,
    map_add Finsupp.degree,Finsupp.degree_single]
  by_cases he : e.degree = d-1
  · simp [he,Nat.sub_add_cancel hd]
  simp [he,show e.degree + 1 ≠ d by omega]

end BeyondBox.Smooth
