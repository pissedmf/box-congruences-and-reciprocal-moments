module

public import BeyondBox.ExpansionReduction.Slices
public import BeyondBox.ExpansionReduction.Degree
public import BeyondBox.ExpansionReduction.Affine
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Orienting a two-coordinate restriction by degree
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {G : K[X][Y]} {Q T : K[X]}

/-- The first coordinate is an eligible orientation unless its degree is smaller. -/
def Aligned (G : K[X][Y]) : Prop :=
  0 < G.natDegree → (Bivariate.swap G).natDegree ≤ G.natDegree → ShiftForm G

def SimplePlane (G : K[X][Y]) : Prop :=
  G.natDegree = 0 ∨ ∃ Q T : K[X], G = (Q.map C).comp (X+C T) ∧ T.natDegree ≤ 1

lemma shift_outer (Q T : K[X]) : ((Q.map C).comp (X+C T)).natDegree = Q.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_map]

lemma shift_section (Q T : K[X]) (y : K) :
    sectionAt ((Q.map C).comp (X+C T)) y = Q.comp (X + C (T.eval y)) := by
  have hid : (evalRingHom y).comp C = RingHom.id K := by ext; simp
  rw [sectionAt, map_comp, Polynomial.map_map, hid, Polynomial.map_id, Polynomial.map_add,
    map_C, map_X, coe_evalRingHom]

lemma swap_section (G : K[X][Y]) (x : K) :
    sectionAt (Bivariate.swap G) x = G.eval (C x) := by
  induction G using Polynomial.induction_on' with
  | add _ _ ha hb =>
    rw [map_add, sectionAt, Polynomial.map_add, ← sectionAt, ← sectionAt, ha, hb, eval_add]
  | monomial n P =>
    have hid : (evalRingHom x).comp C = RingHom.id K := by ext; simp
    rw [Bivariate.swap_monomial, sectionAt, Polynomial.map_mul, Polynomial.map_map, hid, Polynomial.map_id, map_C,
      coe_evalRingHom, eval_pow, eval_X, ← C_mul_X_pow_eq_monomial, eval_mul, eval_C,
      eval_pow, eval_X, C_pow]

lemma shift_inner (Q T : K[X]) (x : K) :
    sectionAt (Bivariate.swap ((Q.map C).comp (X+C T))) x = Q.comp (C x + T) := by
  rw [swap_section, eval_comp, eval_add, eval_X, eval_C, eval_map]
  rfl

lemma inner_lower (Q T : K[X]) :
    Q.natDegree * T.natDegree ≤ (Bivariate.swap ((Q.map C).comp (X+C T))).natDegree := by
  have hh := natDegree_map_le (p := Bivariate.swap ((Q.map C).comp (X+C T))) (f := evalRingHom 0)
  rw [← sectionAt, shift_inner, C_0, zero_add, natDegree_comp] at hh
  exact hh

lemma simple_of_pair (h : Aligned G) (hs : Aligned (Bivariate.swap G)) : SimplePlane G := by
  rcases G.natDegree.eq_zero_or_pos with h0|h0
  · exact Or.inl h0
  rcases le_or_gt (Bivariate.swap G).natDegree G.natDegree with hd|hd
  · obtain ⟨Q,T,hq⟩ := h h0 hd
    refine Or.inr ⟨Q,T,hq,?_⟩
    rw [hq, shift_outer] at h0 hd
    exact Nat.le_of_mul_le_mul_left ((inner_lower Q T).trans (hd.trans (Nat.mul_one _).ge)) h0
  · obtain ⟨Q,T,hq⟩ := hs (h0.trans hd) (by rw [Bivariate.swap_swap_apply]; exact hd.le)
    have hq' : G = Bivariate.swap ((Q.map C).comp (X+C T)) := by
      rw [← hq, Bivariate.swap_swap_apply]
    rw [hq, shift_outer] at hd
    rw [hq'] at hd
    have ht : T.natDegree = 0 := by
      by_contra ht
      exact hd.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht)).trans (inner_lower Q T))
    have hz : (Q.map C).comp (X+C T) = (Q.comp (X+C (T.coeff 0))).map C := by
      rw [map_comp, Polynomial.map_add, map_X, map_C, ← eq_C_of_natDegree_eq_zero ht]
    rw [hq', hz, Bivariate.swap_map_C, natDegree_C] at h0
    omega

lemma simple_sections (h : SimplePlane G) (x y : K) :
    (sectionAt G x).natDegree = (sectionAt G y).natDegree ∧
    (0 < (sectionAt G x).natDegree →
      (sectionAt G x).leadingCoeff = (sectionAt G y).leadingCoeff) := by
  rcases h with h0|⟨Q,T,rfl,_⟩
  · have he (z : K) : (sectionAt G z).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_map_le.trans h0.le)
    simp [he]
  · rw [shift_section, shift_section, shift_degree, shift_degree,
      leadingCoeff_comp (by simp), leadingCoeff_comp (by simp), leadingCoeff_X_add_C,
      leadingCoeff_X_add_C]
    simp

lemma simple_transport (h : SimplePlane G) (x y : K) (he : 0 < (sectionAt G y).natDegree) :
    ∃ a : K, (∀ t, sectionAt G t = (sectionAt G y).comp (X+C (a*(t-y)))) ∧
      (sectionAt (Bivariate.swap G) x).natDegree ≤ (sectionAt G y).natDegree ∧
      (sectionAt (Bivariate.swap G) x).coeff (sectionAt G y).natDegree =
        a^(sectionAt G y).natDegree * (sectionAt G y).leadingCoeff := by
  rcases h with h0|⟨Q,T,rfl,ht⟩
  · exact (he.not_ge (natDegree_map_le.trans h0.le)).elim
  have ht' := eq_X_add_C_of_degree_le_one (p := T)
    (degree_le_natDegree.trans (by exact_mod_cast ht))
  let a := T.coeff 1
  let b := T.coeff 0
  have hdeg : (sectionAt ((Q.map C).comp (X+C T)) y).natDegree = Q.natDegree := by
    rw [shift_section, shift_degree]
  rw [hdeg] at he
  rw [hdeg, shift_inner]
  refine ⟨a, ?_, ?_, ?_⟩
  · intro t
    rw [shift_section, shift_section, comp_assoc, add_comp, X_comp, C_comp, ht']
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [add_assoc, ← C_add]
    congr 3
    unfold a
    ring
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ ((natDegree_add_le _ _).trans
      (max_le (by simp) ht))).trans (Nat.mul_one _).le
  · have hh : C x + T = C a * X + C (x+b) := by
      rw [ht', C_add]
      unfold a b
      ring
    rw [hh, shift_section, leadingCoeff_comp (by simp), leadingCoeff_X_add_C, one_pow, mul_one]
    by_cases ha : a = 0
    · rw [ha, C_0, zero_mul, zero_add, comp_C,
        coeff_C_of_ne_zero he.ne', zero_pow he.ne', zero_mul]
    · have hh' : (Q.comp (C a * X + C (x+b))).natDegree = Q.natDegree := by
        rw [natDegree_comp, natDegree_add_eq_left_of_natDegree_lt
          (by rw [natDegree_C_mul_X _ ha, natDegree_C]; decide), natDegree_C_mul_X _ ha,
          mul_one]
      exact (show _ = (Q.comp (C a * X + C (x+b))).leadingCoeff by
        rw [leadingCoeff, hh']).trans (affine_slope rfl ha _)

end BeyondBox.ExpansionReduction
