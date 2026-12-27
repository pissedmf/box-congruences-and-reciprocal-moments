module

public import BeyondBox.ExpansionReduction.Affine
public import BeyondBox.ExpansionReduction.Degree
public import BeyondBox.StructuredEnergy.Base

/-!
# Regular rows and their affine identifications
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open BeyondBox.StructuredEnergy

variable {K : Type*} [Field K] {P Q : K[X]} {e d : ℕ}

lemma lines_card [Fintype K] (hq : Q.natDegree = e) (he : 0 < e) (hc : (e : K) ≠ 0) :
    (lines P Q).card ≤ e := by
  have h0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (he.trans_eq hq.symm))
  let T := X^e - C (P.leadingCoeff / Q.leadingCoeff)
  have ht : T.natDegree = e := by
    rw [show T = X^e - C (P.leadingCoeff / Q.leadingCoeff) from rfl,
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_C]; exact he),
      natDegree_X_pow]
  refine (card_root_bound (ne_zero_of_natDegree_gt (he.trans_eq ht.symm))
    (f := Prod.fst) ?_ ?_).trans ht.le
  · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ h
    change a = c at h
    subst c
    obtain ⟨ha, hb⟩ := mem_lines.mp h₁
    exact Prod.ext rfl (affine_intercept_unique hq he hc ha (hb.symm.trans (mem_lines.mp h₂).2))
  · intro ℓ h
    rw [show T = X^e - C (P.leadingCoeff / Q.leadingCoeff) from rfl,
      eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    exact (eq_div_iff h0).mpr (lines_slope hq h).2

variable {A B : Finset K} {F : K[X][Y]} {y : K}

lemma good_degree (hy : y ∈ good F B) :
    (sectionAt F y).natDegree = F.natDegree :=
  natDegree_map_of_leadingCoeff_ne_zero _ (mem_filter.mp hy).2

lemma good_lead (hy : y ∈ good F B) :
    (sectionAt F y).leadingCoeff = F.leadingCoeff.eval y :=
  leadingCoeff_map_of_leadingCoeff_ne_zero _ (mem_filter.mp hy).2

lemma mem_good : y ∈ good F B ↔ y ∈ B ∧ F.leadingCoeff.eval y ≠ 0 := mem_filter

lemma good_regular [DecidableEq K] (h : BoxDeg F d) (he : 0 < F.natDegree) :
    StructuredEnergy.Regular A B (good F B) (value F) d F.natDegree := by
  refine ⟨fun _ hy => (mem_good.mp hy).1, ?_, ?_⟩
  · have hn := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt he)
    refine (card_root_bound hn (f := id) (Function.injective_id.injOn) ?_).trans
      ((coeff_degree F F.natDegree).trans h.2)
    intro y hy
    obtain ⟨hy, hg⟩ := mem_sdiff.mp hy
    exact not_not.mp fun hn => hg (mem_good.mpr ⟨hy, hn⟩)
  · intro y hy t
    have hdeg : (sectionAt F y - C t).natDegree = F.natDegree := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [good_degree hy, natDegree_C]; exact he),
        good_degree hy]
    refine (card_root_bound (ne_zero_of_natDegree_gt (he.trans_eq hdeg.symm))
      (f := id) (Function.injective_id.injOn) ?_).trans hdeg.le
    intro x hx
    rw [eval_sub, eval_C, sectionAt_eval, sub_eq_zero]
    exact (mem_filter.mp hx).2

end BeyondBox.ExpansionReduction
