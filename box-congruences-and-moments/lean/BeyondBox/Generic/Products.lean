module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Polynomials over products of fields

Uniformly bounded families can be assembled coefficient by coefficient.
A finite list with no common zero remains nonzero at some index under
every homomorphism from the product to a field.
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.Generic

variable {I J : Type*} {F : I → Type*} [∀ i, Field (F i)] {L : Type*} [Field L]
  {d : ℕ}

abbrev proj (F : I → Type*) [∀ i, Field (F i)] (i : I) := Pi.evalRingHom F i

theorem separate {P Q : Polynomial (∀ i, F i)} (h : ∀ i, P.map (proj F i) = Q.map (proj F i)) :
    P = Q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  funext i
  have he := congrArg (fun p : Polynomial (F i) => p.coeff n) (h i)
  simp only [coeff_map] at he
  exact he

theorem degree_limit {P : Polynomial (∀ i, F i)} (h : ∀ i, (P.map (proj F i)).natDegree ≤ d) :
    P.natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  funext i
  have he := coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hn)
  rw [coeff_map] at he
  exact he

theorem assemble (p : ∀ i, Polynomial (F i)) (hd : ∀ i, (p i).natDegree ≤ d) :
    ∃ P : Polynomial (∀ i, F i), P.natDegree ≤ d ∧ ∀ i, P.map (proj F i) = p i := by
  let P : Polynomial (∀ i, F i) := ∑ n ∈ range (d+1), C (fun i => (p i).coeff n) * X^n
  have h (i) : P.map (proj F i) = p i := by
    refine Eq.trans ?_ ((p i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hd i))).symm
    change (mapRingHom (proj F i)) P = _
    unfold P
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul,map_pow]
    change Polynomial.map _ (C _) * (Polynomial.map _ X)^n = _
    rw [map_C,map_X]
    rfl
  exact ⟨P,degree_limit fun i => (congrArg natDegree (h i)).le.trans (hd i),h⟩

theorem one_survives [Fintype J] (q : (∀ i, F i) →+* L)
    (v : J → ∀ i, F i) (h : ∀ i, ∃ j, v j i ≠ 0) :
    ∃ j, q (v j) ≠ 0 := by
  by_contra! hn
  have he : ∏ j, (1 - v j * (v j)⁻¹) = 0 := by
    funext i
    obtain ⟨j,hj⟩ := h i
    change proj F i (∏ j, (1 - v j * (v j)⁻¹)) = 0
    rw [map_prod]
    exact prod_eq_zero (mem_univ j) (sub_eq_zero.mpr (mul_inv_cancel₀ hj).symm)
  have hh := congrArg q he
  simp [map_prod,hn] at hh

theorem degree_preserved (q : (∀ i, F i) →+* L) (P : Polynomial (∀ i, F i))
    (h : ∀ i, (P.map (proj F i)).natDegree = d) : (P.map q).natDegree = d := by
  rcases d.eq_zero_or_pos with h0|h0
  · exact Nat.eq_zero_of_le_zero
      ((natDegree_map_le (f := q)).trans (degree_limit (fun i => (h i).le) |>.trans_eq h0)) |>.trans h0.symm
  apply natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_map_le.trans (degree_limit fun i => (h i).le))
  rw [coeff_map]
  have hu : P.coeff d * (P.coeff d)⁻¹ = 1 := by
    funext i
    have hz : P.map (proj F i) ≠ 0 := ne_zero_of_natDegree_gt (h0.trans_eq (h i).symm)
    have h' := leadingCoeff_ne_zero.mpr hz
    rw [leadingCoeff,h i, coeff_map] at h'
    exact mul_inv_cancel₀ h'
  intro hz
  have he := congrArg q hu
  simp [hz] at he

end BeyondBox.Generic
