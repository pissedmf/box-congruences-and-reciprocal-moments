module

public import BeyondBox.Icosahedron.Generic
public import BeyondBox.Icosahedron.Pointed
public import BeyondBox.Icosahedron.Critical
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# A point of the generic quintic and a lower bound on geometric monodromy
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron


variable {K : Type*} [Field K]

/-- The parameter obtained by evaluating the rational map at the indeterminate. -/
def parameter (u : K) : RatFunc K :=
  -(algebraMap K[X] (RatFunc K)) (PPoly u) / algebraMap K[X] (RatFunc K) QPoly

theorem Q_in_fraction : algebraMap K[X] (RatFunc K) QPoly ≠ 0 :=
  fun h => Q_ne_zero (IsFractionRing.injective K[X] (RatFunc K) (h.trans (map_zero _).symm))

theorem parameter_root (u : K) :
    (fPoly (RatFunc.C u) (parameter u)).eval RatFunc.X = 0 := by
  rw [eval_fPoly, f_eq]
  have hP : P (RatFunc.C u) RatFunc.X = algebraMap K[X] (RatFunc K) (PPoly u) := by
    simp [PPoly, P, map_ofNat]
  have hQ : Q (RatFunc.X : RatFunc K) = algebraMap K[X] (RatFunc K) QPoly := by
    simp [QPoly, Q, map_ofNat]
  rw [hP, hQ, parameter, div_mul_cancel₀ _ Q_in_fraction, add_neg_cancel]

theorem parameter_transcendental (u : K) : Transcendental K (parameter u) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨v, hv⟩
  have e := parameter_root u
  rw [hv] at e
  have em : algebraMap K[X] (RatFunc K) (fPoly u v) = 0 := by
    rw [eval_fPoly] at e
    simpa [fPoly, f, map_ofNat] using e
  exact (fPoly_monic _ _).ne_zero (IsFractionRing.injective K[X] (RatFunc K)
    (em.trans (map_zero _).symm))

theorem sameFibre_fraction (u : K) :
    (sameFibre u).map (algebraMap K[X] (RatFunc K)) =
      C (algebraMap K[X] (RatFunc K) QPoly) * fPoly (RatFunc.C u) (parameter u) := by
  let φ := algebraMap K[X] (RatFunc K)
  have he : (PPoly (C u)).map φ = PPoly (RatFunc.C u) := by
    simp [φ, PPoly, P]
  have he' : (QPoly : K[X][X]).map φ = QPoly := by simp [QPoly, Q]
  have e : φ QPoly * parameter u = -φ (PPoly u) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ Q_in_fraction
  rw [sameFibre, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C,
    he, he', fPoly_eq, mul_add, ← mul_assoc, ← map_mul, e, map_neg, neg_mul, sub_eq_add_neg]

theorem parameter_factor [IsAlgClosed K] (u : K) (h3 : (3 : K) ≠ 0) (hB : B₀ u ≠ 0) :
    ∃ q : (RatFunc K)[X], q ∣ fPoly (RatFunc.C u) (parameter u) ∧
      Irreducible q ∧ 3 ≤ q.natDegree := by
  obtain ⟨q, hq, hi, hd⟩ := sameFibre_factor u h3 hB
  let φ := algebraMap K[X] (RatFunc K)
  refine ⟨q.map φ, ?_, ?_, ?_⟩
  · have h := Polynomial.map_dvd φ hq
    rw [sameFibre_fraction] at h
    have h' := dvd_mul_of_dvd_right h (C (φ QPoly)⁻¹)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ Q_in_fraction, map_one, one_mul] at h'
    exact h'
  · exact ((hi.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map).mp hi
  · rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
    exact hd

theorem generic_F_ne_zero (E : Type*) [Field E] [Algebra K[X] E] [IsFractionRing K[X] E]
    (u : K) (h3 : (3 : K) ≠ 0) :
    F (algebraMap K[X] E (C u)) (algebraMap K[X] E X) ≠ 0 := by
  rw [← map_F]
  intro h
  have he : FPoly u = 0 := IsFractionRing.injective K[X] E (h.trans (map_zero _).symm)
  have hd := FPoly_deg u h3
  rw [he, natDegree_zero] at hd
  contradiction

theorem generic_gal_lower (E : Type*) [Field E] [Algebra K[X] E] [IsFractionRing K[X] E]
    [IsAlgClosed K] (u : K) (h3 : (3 : K) ≠ 0) (hB : B₀ u ≠ 0) :
    15 ≤ Nat.card (fPoly (algebraMap K[X] E (C u)) (algebraMap K[X] E X)).Gal := by
  let i := algebraMap K[X] E
  let g := (aeval (R := K) (parameter u)).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp (parameter_transcendental u)
  let j : E →+* RatFunc K := IsFractionRing.lift hg
  let : Algebra E (RatFunc K) := j.toAlgebra
  let p := fPoly (i (C u)) (i X)
  have he : p.map (algebraMap E (RatFunc K)) = fPoly (RatFunc.C u) (parameter u) := by
    change p.map j = _
    unfold p j i
    rw [map_fPoly, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    simp [g]
  obtain ⟨q, hq, hi, hd⟩ := parameter_factor u h3 hB
  have hx := parameter_root u
  rw [← he] at hx hq
  have h := gal_card_of_point_factor (generic_irreducible_fraction E u hB)
    (separable_f _ _ (generic_F_ne_zero E u h3)) RatFunc.X hx hq hi (by omega)
  rw [fPoly_deg] at h
  exact (Nat.mul_le_mul_left 5 hd).trans h

end BeyondBox.Icosahedron
