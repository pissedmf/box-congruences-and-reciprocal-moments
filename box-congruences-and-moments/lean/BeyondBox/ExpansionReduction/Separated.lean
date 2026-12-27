module

public import BeyondBox.ExpansionReduction.Degree
public import BeyondBox.ExpansionReduction.Paths

/-!
# The polynomially parametrized components of a separated curve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {P Q : K[X]} {e d : ℕ} {G : K[X][Y]}

def separated (P Q : K[X]) : K[X][Y] := P.map C - C Q

lemma separated_along (U V : K[X]) :
    along U V (separated P Q) = P.comp U - Q.comp V := by
  rw [separated, map_sub, along_map_C, along_C]

lemma separated_value (x y : K) :
    value (separated P Q) x y = P.eval x - Q.eval y := by
  rw [separated, value, evalEval_sub, evalEval_map_C, evalEval_C]

lemma separated_degree (hp : P.natDegree = e) (he : 0 < e) :
    (separated P Q).natDegree = e := by
  rw [separated, natDegree_sub_eq_left_of_natDegree_lt (by
    rw [natDegree_C, natDegree_map, hp]; exact he), natDegree_map, hp]

lemma separated_box (hp : P.natDegree = e) (hq : Q.natDegree = e)
    (he : 0 < e) (hd : e ≤ d) : BoxDeg (separated P Q) d := by
  refine ⟨(separated_degree hp he).trans_le hd, ?_⟩
  rw [separated, map_sub, Bivariate.swap_map_C, Bivariate.swap_C]
  exact (natDegree_sub_le _ _).trans (by rw [natDegree_C, natDegree_map, hq]; exact max_le (by omega) hd)

lemma separated_section_ne (hp : P.natDegree = e) (he : 0 < e) (y : K) :
    sectionAt (separated P Q) y ≠ 0 := by
  intro h
  have hh : (separated P Q).eval₂ (compRingHom (C y)) X = 0 :=
    (along_X_C _ y).trans h
  change along X (C y) (separated P Q) = 0 at hh
  rw [separated_along, comp_X, comp_C, sub_eq_zero] at hh
  rw [hh, natDegree_C] at hp
  omega

lemma along_line (F : K[X][Y]) (U T : K[X]) :
    along U (T.comp U) F = ((Bivariate.swap F).eval T).comp U := by
  induction F using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add, ha, hb, map_add, eval_add, add_comp]
  | monomial n R =>
    rw [Bivariate.swap_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      along_C, along_X, eval_mul, eval_C, eval_map, mul_comp, pow_comp, X_comp]
    exact congrArg (· * U^n) (comp_assoc R T U).symm

lemma line_component {T U : K[X]} (hir : Irreducible G) (hu : U.natDegree ≠ 0)
    (h : along U (T.comp U) G = 0) (x y : K) (hw : value G x y = 0) : y = T.eval x := by
  rw [along_line] at h
  have hd : X - C T ∣ Bivariate.swap G := dvd_iff_isRoot.mpr (comp_cancel_zero hu h)
  have hd' := map_dvd Bivariate.swap hd
  rw [Bivariate.swap_swap_apply] at hd'
  have hn : ¬ IsUnit (Bivariate.swap (X-C T)) := by
    intro hh
    have hh' := (hh.map Bivariate.swap).map (evalRingHom T)
    rw [Bivariate.swap_swap_apply, coe_evalRingHom, eval_sub, eval_X, eval_C, sub_self] at hh'
    exact not_isUnit_zero hh'
  have hdvd := ((hir.dvd_iff.mp hd').resolve_left hn).dvd
  have hv := evalEval_dvd y x hdvd
  change value G x y ∣ value (Bivariate.swap (X-C T)) x y at hv
  rw [hw, zero_dvd_iff, eval_swap, value, evalEval_sub, evalEval_X, evalEval_C] at hv
  exact sub_eq_zero.mp hv

/-- A geometric component containing a nonconstant polynomial path is a line. -/
lemma separated_line (hp : P.natDegree = e) (hq : Q.natDegree = e)
    (he : 0 < e) (hc : (e : K) ≠ 0) (hir : Irreducible G)
    (hd : G ∣ separated P Q) (hf : ¬ PathFree G) :
    ∃ a b : K, a ≠ 0 ∧ P = Q.comp (C a * X + C b) ∧
      ∀ x y, value G x y = 0 → y = a*x+b := by
  unfold PathFree at hf
  obtain ⟨U,hf⟩ := not_forall.mp hf
  obtain ⟨V,hf⟩ := not_forall.mp hf
  obtain ⟨hz,hne⟩ := not_imp.mp hf
  have hh := map_dvd (along U V) hd
  rw [hz, zero_dvd_iff, separated_along, sub_eq_zero] at hh
  have hu : U.natDegree ≠ 0 := by
    intro h0
    have hd' := congrArg Polynomial.natDegree hh
    rw [natDegree_comp, natDegree_comp, hp, hq] at hd'
    exact hne ⟨h0, (Nat.eq_of_mul_eq_mul_left he hd').symm.trans h0⟩
  obtain ⟨a,b,ha,hv,hp'⟩ := path_is_affine hp hq he hc hu hh
  rw [hv] at hz
  exact ⟨a,b,ha,hp', fun x y hxy => by
    simpa only [eval_add, eval_mul, eval_C, eval_X] using line_component hir hu hz x y hxy⟩

end BeyondBox.ExpansionReduction
