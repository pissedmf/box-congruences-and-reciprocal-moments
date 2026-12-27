module

public import BeyondBox.Icosahedron.Discriminants
public import BeyondBox.Icosahedron.Pole
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The generic quintic and the degree loss at a simple pole
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron


variable {K : Type*} [Field K]

theorem Q_ne_zero : (QPoly : K[X]) ≠ 0 := by
  intro h
  have d := QPoly_deg (K := K)
  rw [h, natDegree_zero] at d
  contradiction

theorem generic_irreducible (u : K) (hB : B₀ u ≠ 0) :
    Irreducible (fPoly (C u) X) := by
  have e : Bivariate.swap (C (QPoly : K[X]) * X + C (PPoly u)) = fPoly (C u) X := by
    rw [map_add, map_mul, Bivariate.swap_C, Bivariate.swap_C, Bivariate.swap_Y, fPoly_eq]
    rw [add_comm, mul_comm]
    simp [PPoly, QPoly, P, Q]
  rw [← e, MulEquiv.irreducible_iff]
  exact irreducible_C_mul_X_add_C Q_ne_zero (isCoprime_P_Q u hB).symm.isRelPrime

theorem generic_irreducible_fraction (E : Type*) [Field E] [Algebra K[X] E]
    [IsFractionRing K[X] E] (u : K) (hB : B₀ u ≠ 0) :
    Irreducible (fPoly (algebraMap K[X] E (C u)) (algebraMap K[X] E X)) := by
  rw [← map_fPoly, ← (fPoly_monic _ _).isPrimitive.irreducible_iff_irreducible_map_fraction_map]
  exact generic_irreducible u hB

/-- If a polynomial loses at least n degrees where its leading coefficient
has a simple zero, a single irreducible factor accounts for the whole loss. -/
theorem factor_of_degree_loss (r : K) (n : ℕ) (p : K[X][X])
    (h : p.map (evalRingHom r) ≠ 0) (hs : ¬ (X - C r) ^ 2 ∣ p.leadingCoeff)
    (hd : (p.map (evalRingHom r)).natDegree + n ≤ p.natDegree) (hn : 0 < n) :
    ∃ q : K[X][X], q ∣ p ∧ Irreducible q ∧ n ≤ q.natDegree := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at h
  | unit p hp => rw [natDegree_eq_zero_of_isUnit hp] at hd; omega
  | mul a i ha hi ih =>
    by_cases hni : n ≤ i.natDegree
    · exact ⟨i, dvd_mul_right _ _, hi, hni⟩
    rw [Polynomial.map_mul] at h hd
    obtain ⟨hi', ha'⟩ := mul_ne_zero_iff.mp h
    rw [natDegree_mul hi.ne_zero ha, natDegree_mul hi' ha'] at hd
    rw [leadingCoeff_mul] at hs
    have va : (X - C r) ∣ a.leadingCoeff := by
      rw [dvd_iff_isRoot]
      by_contra e
      have e' : (a.map (evalRingHom r)).natDegree = a.natDegree :=
        natDegree_map_eq_iff.mpr (Or.inl e)
      omega
    have vi : (evalRingHom r) i.leadingCoeff ≠ 0 := by
      intro e
      exact hs (by rw [sq]; exact mul_dvd_mul (dvd_iff_isRoot.mpr e) va)
    rw [natDegree_map_eq_iff.mpr (Or.inl vi)] at hd
    obtain ⟨q, hq, hqi, hqd⟩ := ih ha'
      (fun e => hs (dvd_mul_of_dvd_right e i.leadingCoeff)) (by omega)
    exact ⟨q, dvd_mul_of_dvd_right hq i, hqi, hqd⟩

/-- The equation for two points above the same value of the rational map. -/
def sameFibre (u : K) : K[X][X] :=
  C QPoly * PPoly (C u) - C (PPoly u) * QPoly

theorem sameFibre_degree (u : K) :
    (sameFibre u).natDegree = 5 ∧ (sameFibre u).leadingCoeff = QPoly := by
  have h : (C (PPoly u) * (QPoly : K[X][X])).natDegree <
      (C QPoly * PPoly (C u)).natDegree := by
    rw [natDegree_C_mul Q_ne_zero, PPoly_deg]
    have e := natDegree_mul_le (p := C (PPoly u)) (q := (QPoly : K[X][X]))
    rw [natDegree_C, QPoly_deg] at e
    omega
  unfold sameFibre
  rw [natDegree_sub_eq_left_of_natDegree_lt h,
    leadingCoeff_sub_of_degree_lt (degree_lt_degree h), leadingCoeff_mul, leadingCoeff_C,
    (PPoly_monic _).leadingCoeff, mul_one, natDegree_C_mul Q_ne_zero, PPoly_deg]
  exact ⟨rfl, rfl⟩

theorem sameFibre_factor [IsAlgClosed K] (u : K) (h3 : (3 : K) ≠ 0) (hB : B₀ u ≠ 0) :
    ∃ q : K[X][X], q ∣ sameFibre u ∧ Irreducible q ∧ 3 ≤ q.natDegree := by
  have hp : (QPoly : K[X]).degree ≠ 0 :=
    (natDegree_pos_iff_degree_pos.mp (by rw [QPoly_deg]; decide)).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hp
  have hQ : Q r = 0 := by simpa [IsRoot] using hr
  have hP : P u r ≠ 0 := fun e => no_pole u 0 r hB
    (by rw [f_eq, e, zero_mul, add_zero]) hQ
  have d : ((sameFibre u).map (evalRingHom r)).natDegree = 2 := by
    have e : (sameFibre u).map (evalRingHom r) = -(C (P u r) * QPoly) := by
      have em : (QPoly : K[X][X]).map (evalRingHom r) = QPoly := by simp [QPoly, Q]
      rw [sameFibre, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        map_C, map_C, em]
      change C (eval r QPoly) * _ - C (eval r (PPoly u)) * QPoly = _
      rw [eval_QPoly, eval_PPoly, hQ, map_zero, zero_mul, zero_sub]
    rw [e, natDegree_neg, natDegree_C_mul hP, QPoly_deg]
  apply factor_of_degree_loss r 3 _ _ _ _ (by decide)
  · intro h
    rw [h, natDegree_zero] at d
    contradiction
  · rw [(sameFibre_degree u).2]
    intro h
    have hd := ((one_lt_rootMultiplicity_iff_isRoot Q_ne_zero).mp
      ((le_rootMultiplicity_iff Q_ne_zero).mpr h)).2
    have e : (QPoly : K[X]).derivative.eval r = 2 * r - 3 := by
      rw [QPoly, Q, derivative_add, map_sub, derivative_X_sq]
      simp
    have hr' : 2 * r - 3 = 0 := e.symm.trans hd
    apply pow_ne_zero 3 h3
    rw [show (3 : K)^3 = 4 * Q r - (2*r-3)^2 by unfold Q; ring, hQ, hr']
    ring
  · rw [d, (sameFibre_degree u).1]

end BeyondBox.Icosahedron
