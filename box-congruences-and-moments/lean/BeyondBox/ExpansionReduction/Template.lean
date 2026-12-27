module

public import BeyondBox.ExpansionReduction.Degree
public import BeyondBox.ExpansionReduction.Affine

/-!
# Interpolation of a row shift from the next coefficient
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {F : K[X][Y]} {Q T : K[X]} {d e : ℕ} {a b : K}

/-- A single template with intercept depending polynomially on the second input. -/
def model (Q : K[X]) (a : K) (T : K[X]) : K[X][Y] :=
  (Q.map C).comp (C (C a)*X + C T)

lemma model_section (Q : K[X]) (a y : K) (T : K[X]) :
    sectionAt (model Q a T) y = Q.comp (C a * X + C (T.eval y)) := by
  have hid : (evalRingHom y).comp C = RingHom.id K := by
    ext x
    simp
  simp only [sectionAt, model, map_comp, Polynomial.map_map, hid, Polynomial.map_id,
    Polynomial.map_add, Polynomial.map_mul, map_C, map_X, coe_evalRingHom, eval_C]

lemma model_shift (Q : K[X]) (ha : a ≠ 0) (T : K[X]) : ShiftForm (model Q a T) := by
  refine ⟨Q.comp (C a * X), C a⁻¹*T, ?_⟩
  rw [model, map_comp, Polynomial.map_mul, map_C, map_X, comp_assoc, mul_comp, C_comp,
    X_comp, mul_add, ← C_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]

lemma model_degree (hq : Q.natDegree ≤ d) (ht : T.natDegree ≤ d) (a : K) :
    (Bivariate.swap (model Q a T)).natDegree ≤ d^2 := by
  let L := C (C a) * X + C T
  have hl : (Bivariate.swap L).natDegree ≤ d := by
    rw [show L = C (C a) * X + C T from rfl, map_add, map_mul, Bivariate.swap_C_C,
      Bivariate.swap_Y, Bivariate.swap_C]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp))
      (by rw [natDegree_map]; exact ht))
  have hq' : Q.map C = ∑ i ∈ range (Q.natDegree + 1), C (C (Q.coeff i)) * X^i := by
    simpa only [natDegree_map, coeff_map] using as_sum_range_C_mul_X_pow (Q.map C)
  change (Bivariate.swap ((compRingHom L) (Q.map C))).natDegree ≤ d^2
  rw [hq', map_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  have hid : i ≤ d := (mem_range_succ_iff.mp hi).trans hq
  rw [coe_compRingHom_apply, mul_comp, C_comp, pow_comp, X_comp, map_mul, map_pow,
    Bivariate.swap_C_C]
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow, sq]; exact Nat.mul_le_mul hid hl)

/-- The only possible intercept of a row identity of slope a. -/
def intercept (F : K[X][Y]) (Q : K[X]) (e : ℕ) (a : K) :=
  C (Q.leadingCoeff * e)⁻¹ *
    (C (a^(e-1))⁻¹ * F.coeff (e-1) - C (Q.coeff (e-1)))

lemma intercept_degree (h : BoxDeg F d) (Q : K[X]) (e : ℕ) (a : K) :
    (intercept F Q e a).natDegree ≤ d := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ (by simp)))
  exact (natDegree_C_mul_le _ _).trans ((coeff_degree F _).trans h.2)

lemma intercept_eval {y : K} (hq : Q.natDegree = e) (he : 0 < e)
    (hc : (e : K) ≠ 0) (ha : a ≠ 0)
    (hy : sectionAt F y = Q.comp (C a*X + C b)) :
    (intercept F Q e a).eval y = b := by
  have hq0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (he.trans_eq hq.symm))
  have hh : (F.coeff (e-1)).eval y =
      (Q.coeff (e-1) + Q.leadingCoeff * (b * e)) * a^(e-1) := by
    rw [← affine_next hq he a b, ← hy, sectionAt, coeff_map, coe_evalRingHom]
  rw [intercept, eval_mul, eval_sub, eval_mul, eval_C, eval_C, eval_C, hh,
    mul_comm _ (a^(e-1)), inv_mul_cancel_left₀ (pow_ne_zero _ ha), add_sub_cancel_left,
    mul_comm b, ← mul_assoc Q.leadingCoeff (e:K) b, inv_mul_cancel_left₀ (mul_ne_zero hq0 hc)]

lemma coincidence_card {A : Finset K} {G : K[X][Y]} (hn : F ≠ G)
    (hd : (Bivariate.swap (F-G)).natDegree ≤ d)
    (hA : ∀ y ∈ A, sectionAt F y = sectionAt G y) : A.card ≤ d := by
  have hne : ∃ i, (F-G).coeff i ≠ 0 := by
    by_contra! h
    exact hn (sub_eq_zero.mp (by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro i
      rw [h i, coeff_zero]))
  obtain ⟨i, hi⟩ := hne
  refine (card_root_bound hi (f := id) Function.injective_id.injOn ?_).trans
    ((coeff_degree _ _).trans hd)
  intro y hy
  have hv : sectionAt (F-G) y = 0 := by
    rw [sectionAt, Polynomial.map_sub, sub_eq_zero]
    exact hA y hy
  have hh := congrArg (fun R : K[X] => R.coeff i) hv
  simpa only [sectionAt, coeff_map, coe_evalRingHom, coeff_zero, id_eq] using hh

lemma fixed_slope_card {A : Finset K} (h : BoxDeg F d) (hd : e ≤ d)
    (hq : Q.natDegree = e) (he : 0 < e) (hc : (e : K) ≠ 0)
    (ha : a ≠ 0) (hn : ¬ ShiftForm F)
    (hA : ∀ y ∈ A, ∃ b, sectionAt F y = Q.comp (C a*X + C b)) : A.card ≤ d^2 := by
  let T := intercept F Q e a
  refine coincidence_card (F := F) (G := model Q a T)
    (fun hh => hn (by rw [hh]; exact model_shift Q ha T)) ?_ ?_
  · rw [map_sub]
    exact (natDegree_sub_le _ _).trans (max_le
      (h.2.trans (Nat.le_self_pow (by decide) _)) (model_degree (hq.trans_le hd)
        (intercept_degree h Q e a) a))
  · intro y hy
    obtain ⟨b,hb⟩ := hA y hy
    rw [model_section, show T.eval y = b from intercept_eval hq he hc ha hb, hb]

end BeyondBox.ExpansionReduction
