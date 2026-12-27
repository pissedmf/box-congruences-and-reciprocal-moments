module

public import BeyondBox.ExpansionReduction.Base
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.LinearCombination

/-!
# Polynomial paths between equally large separated rows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {U V P Q : K[X]} {e : ℕ}

lemma comp_cancel_zero (hu : U.natDegree ≠ 0) (h : P.comp U = 0) : P = 0 := by
  refine (comp_eq_zero_iff.mp h).resolve_right ?_
  rintro ⟨_, he⟩
  exact hu (by rw [he, natDegree_C])

lemma comp_cancel (hu : U.natDegree ≠ 0) (h : P.comp U = Q.comp U) : P = Q := by
  apply sub_eq_zero.mp
  exact comp_cancel_zero hu (by rw [sub_comp, h, sub_self])

/-- The top coefficient of the divided difference of the e-th powers survives. -/
lemma geometric_coefficient (hu : U.natDegree ≠ 0) (hv : V.natDegree = U.natDegree)
    (hl : V.leadingCoeff = U.leadingCoeff) (hc : (e : K) ≠ 0) :
    (∑ i ∈ range e, V^i * U^(e-1-i)).coeff ((e-1)*U.natDegree) ≠ 0 := by
  have hu0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hu)
  have hv0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero (hv.trans_ne hu))
  have aux (i : ℕ) (hi : i ∈ range e) :
      (V^i * U^(e-1-i)).coeff ((e-1)*U.natDegree) = U.leadingCoeff^(e-1) := by
    have hi' := mem_range.mp hi
    have hs : i + (e-1-i) = e-1 := by omega
    have hd : (V^i * U^(e-1-i)).natDegree = (e-1)*U.natDegree := by
      rw [natDegree_mul (pow_ne_zero _ hv0) (pow_ne_zero _ hu0), natDegree_pow,
        natDegree_pow, hv, ← add_mul, hs]
    rw [← hd, coeff_natDegree, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow,
      hl, ← pow_add, hs]
  rw [finsetSum_coeff, sum_congr rfl aux, sum_const, card_range, nsmul_eq_mul]
  exact mul_ne_zero hc (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hu0))

lemma power_difference_rigidity (hu : U.natDegree ≠ 0) (hv : V.natDegree = U.natDegree)
    (hl : V.leadingCoeff = U.leadingCoeff) (hc : (e : K) ≠ 0)
    (h : (V^e - U^e).natDegree ≤ (e-1)*U.natDegree) :
    (V-U).natDegree = 0 := by
  by_cases he : V-U = 0
  · simp [he]
  have hz := geometric_coefficient hu hv hl hc
  have hn := le_natDegree_of_ne_zero hz
  have hne : (∑ i ∈ range e, V^i * U^(e-1-i)) ≠ 0 := by
    intro h0
    exact hz (by rw [h0, coeff_zero])
  rw [← geom_sum₂_mul, natDegree_mul hne he] at h
  omega

private lemma decompose (P U : K[X]) :
    P.eraseLead.comp U + C P.leadingCoeff * U^P.natDegree = P.comp U := by
  have h := congrArg (fun A : K[X] => A.comp U) (eraseLead_add_C_mul_X_pow P)
  simpa only [add_comp, mul_comp, C_comp, pow_comp, X_comp] using h

private lemma degree_drop {a : K} (hp : P.natDegree = e) (hq : Q.natDegree = e)
    (ha : P.leadingCoeff = Q.leadingCoeff * a^e) (hq0 : Q.leadingCoeff ≠ 0)
    (hv : V.natDegree = U.natDegree) (h : P.comp U = Q.comp V) :
    (V^e - (C a * U)^e).natDegree ≤ (e-1)*U.natDegree := by
  have h' := decompose P U
  rw [h, ← decompose Q V, hp, hq, ha, C_mul] at h'
  have he : C Q.leadingCoeff * (V^e - (C a * U)^e) =
      P.eraseLead.comp U - Q.eraseLead.comp V := by
    rw [mul_pow, ← C_pow]
    linear_combination -h'
  rw [← natDegree_C_mul hq0, he]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_comp]
    exact Nat.mul_le_mul_right _ (by simpa [hp] using eraseLead_natDegree_le P)
  · rw [natDegree_comp, hv]
    exact Nat.mul_le_mul_right _ (by simpa [hq] using eraseLead_natDegree_le Q)

/-- In characteristic prime to e, a path on P(U) = Q(V) lies on a line. -/
lemma path_is_affine (hp : P.natDegree = e) (hq : Q.natDegree = e)
    (he : 0 < e) (hc : (e : K) ≠ 0) (hu : U.natDegree ≠ 0)
    (h : P.comp U = Q.comp V) :
    ∃ a b : K, a ≠ 0 ∧ V = (C a * X + C b).comp U ∧ P = Q.comp (C a * X + C b) := by
  have hd := congrArg Polynomial.natDegree h
  rw [natDegree_comp, natDegree_comp, hp, hq] at hd
  have hv := (Nat.eq_of_mul_eq_mul_left he hd).symm
  have hv' := hv.trans_ne hu
  have hx := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hu))
  have hy := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hv'))
  let a := V.leadingCoeff / U.leadingCoeff
  have ha : a ≠ 0 := div_ne_zero hy hx
  have hl : V.leadingCoeff = a * U.leadingCoeff := (div_mul_cancel₀ _ hx).symm
  have hz : P.leadingCoeff = Q.leadingCoeff * a^e := by
    have hlc := congrArg Polynomial.leadingCoeff h
    rw [leadingCoeff_comp hu, leadingCoeff_comp hv', hp, hq, hl, mul_pow, ← mul_assoc] at hlc
    exact mul_right_cancel₀ (pow_ne_zero _ hx) hlc
  have hq0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hq.symm ▸ he : 0 < Q.natDegree))
  have hu' : (C a * U).natDegree = U.natDegree := natDegree_C_mul ha
  have hd' := degree_drop hp hq hz hq0 hv h
  have hd0 := power_difference_rigidity (hu'.trans_ne hu) (hv.trans hu'.symm)
    (by rw [leadingCoeff_mul, leadingCoeff_C, hl]) hc (by rw [hu']; exact hd')
  let b := (V-C a*U).coeff 0
  have hvb : V = (C a * X + C b).comp U := by
    have hh : V-C a*U = C b := eq_C_of_natDegree_eq_zero hd0
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp, add_comm]
    exact sub_eq_iff_eq_add.mp hh
  exact ⟨a, b, ha, hvb, comp_cancel hu (by rw [h, comp_assoc, ← hvb])⟩

end BeyondBox.ExpansionReduction
