module

public import BeyondBox.ExpansionReduction.Base

/-!
# Coordinate degrees and univariate sections
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

variable {K L ι : Type*} [Field K] [Field L]
variable {F G : K[X][Y]} {d : ℕ}

lemma swap_coeff (F : K[X][Y]) (i j : ℕ) :
    ((Bivariate.swap F).coeff j).coeff i = (F.coeff i).coeff j := by
  induction F using Polynomial.induction_on' with
  | add _ _ ha hb => simp [ha, hb]
  | monomial m P =>
    induction P using Polynomial.induction_on' with
    | add _ _ ha hb => simp [ha, hb]
    | monomial n a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = i <;> by_cases hn : n = j <;> simp [coeff_monomial, hm, hn]

lemma coeff_degree (F : K[X][Y]) (i : ℕ) :
    (F.coeff i).natDegree ≤ (Bivariate.swap F).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← swap_coeff, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

lemma swap_degree (h : ∀ i, (F.coeff i).natDegree ≤ d) :
    (Bivariate.swap F).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  rw [swap_coeff, coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hj), coeff_zero]

lemma BoxDeg.of_dvd (h : BoxDeg F d) (hf : F ≠ 0) (hd : G ∣ F) : BoxDeg G d := by
  exact ⟨(natDegree_le_of_dvd hd hf).trans h.1,
    (natDegree_le_of_dvd (map_dvd Bivariate.swap hd)
      (by simpa using hf)).trans h.2⟩

lemma BoxDeg.map (h : BoxDeg F d) (φ : K →+* L) :
    BoxDeg (F.map (mapRingHom φ)) d := by
  refine ⟨natDegree_map_le.trans h.1, swap_degree fun i => ?_⟩
  rw [coeff_map, coe_mapRingHom]
  exact natDegree_map_le.trans ((coeff_degree F i).trans h.2)

lemma eval_swap (F : K[X][Y]) (x y : K) :
    value (Bivariate.swap F) x y = value F y x := by
  exact (congrFun (coe_aevalAeval_eq_evalEval y x) _).symm.trans
    ((Bivariate.aevalAeval_swap y x F).trans (congrFun (coe_aevalAeval_eq_evalEval x y) F))

lemma along_C (U V Q : K[X]) : along U V (C Q) = Q.comp V := by
  simp [along]

lemma along_X (U V : K[X]) : along U V X = U := by
  simp [along]

lemma along_map_C (U V Q : K[X]) : along U V (Q.map C) = Q.comp U := by
  induction Q using Polynomial.induction_on' with
  | add _ _ ha hb => rw [Polynomial.map_add, map_add, ha, hb, add_comp]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, map_pow,
      along_C, along_X, C_comp, mul_comp, pow_comp, X_comp]

lemma along_X_C (F : K[X][Y]) (y : K) : along X (C y) F = sectionAt F y := by
  induction F using Polynomial.induction_on' with
  | add _ _ ha hb =>
    rw [map_add, ha, hb]
    exact (Polynomial.map_add _).symm
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [comp_C, sectionAt]

lemma PathFree.section_ne (h : PathFree F) (y : K) : sectionAt F y ≠ 0 := by
  intro h0
  have he := (h X (C y) (by rw [along_X_C, h0])).1
  simp at he

lemma card_root_bound {s : Finset ι} {f : ι → K} {P : K[X]} (hn : P ≠ 0)
    (hin : Set.InjOn f s) (hv : ∀ x ∈ s, P.eval (f x) = 0) :
    s.card ≤ P.natDegree := by
  refine (card_le_card_of_injOn f (t := P.roots.toFinset) ?_ hin).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' _))
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hv x hx))

end BeyondBox.ExpansionReduction
