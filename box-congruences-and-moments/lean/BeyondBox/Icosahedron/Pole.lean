module

public import BeyondBox.Icosahedron.Quintic
public import BeyondBox.Icosahedron.Remainder

/-!
# The poles and coprimality of P and Q
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

open Certificate

variable {K : Type*} [CommRing K]

theorem QPoly_vec : (QPoly : K[X]) = vec2 1 (-3) 9 := by
  simp [QPoly, Q, vec2, map_ofNat]
  ring

theorem PPoly_vec (u : K) : PPoly u =
    vec5 1 u (-(6 * u + 10)) 0 (-u ^ 2 + 12 * u + 25) (u ^ 3 + 24 * u ^ 2 + 27 * u - 24) := by
  simp [PPoly, P, vec5, map_ofNat]
  ring

theorem fPoly_eq (u v : K) : fPoly u v = PPoly u + C v * QPoly := f_eq (C u) (C v) X

theorem QPoly_deg [Nontrivial K] : (QPoly : K[X]).natDegree = 2 := by
  rw [QPoly_vec]
  exact natDegree_eq_of_le_of_coeff_ne_zero (vec2_deg _ _ _) (by simp)

theorem PPoly_deg [Nontrivial K] (u : K) : (PPoly u).natDegree = 5 := by
  rw [PPoly_vec]
  exact natDegree_eq_of_le_of_coeff_ne_zero (vec5_deg _ _ _ _ _ _) (by simp)

theorem PPoly_monic (u : K) : (PPoly u).Monic := by
  rw [PPoly_vec]
  exact monic_of_natDegree_le_of_coeff_eq_one 5 (vec5_deg _ _ _ _ _ _) (by simp)

private theorem resultant_linear_Q (a b : K) :
    (vec1 a b).resultant QPoly 1 2 = b ^ 2 + 3 * a * b + 9 * a ^ 2 := by
  have e : (vec1 a b).sylvester QPoly 1 2 = !![9,b,0; -3,a,b; 1,0,a] := by
    rw [QPoly_vec]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sylvester, Fin.addCases, vec1, vec2, coeff_C, coeff_X]
  rw [resultant, e]
  simp [Matrix.det_fin_three]
  ring

theorem resultant_P_Q (u : K) :
    (PPoly u).resultant QPoly 5 2 = B₀ u ^ 3 := by
  let a := -u ^ 2 - 15 * u - 56
  let b := u ^ 3 + 24 * u ^ 2 + 189 * u + 489
  let q := vec3 1 (u + 3) (-3 * u - 10) (-18 * u - 57)
  have he : PPoly u = vec1 a b + QPoly * q := by
    simp [PPoly, P, QPoly, Q, vec1, vec3, a, b, q, map_ofNat]
    ring
  have hQ : (QPoly : K[X]).natDegree ≤ 2 := by rw [QPoly_vec]; apply vec2_deg
  have hq : q.natDegree + 2 ≤ 5 := Nat.add_le_add_right (vec3_deg _ _ _ _) 2
  have hc : (QPoly : K[X]).coeff 2 = 1 := by rw [QPoly_vec, vec2_lead]
  rw [he, resultant_add_mul_left _ _ _ _ _ hq hQ,
    resultant_add_left_deg _ _ _ _ 4 (vec1_deg a b), hc, resultant_linear_Q]
  unfold a b B₀
  ring

theorem isCoprime_P_Q {L : Type*} [Field L] (u : L) (hB : B₀ u ≠ 0) :
    IsCoprime (PPoly u) QPoly := by
  rw [← isUnit_resultant_iff_isCoprime (PPoly_monic u), PPoly_deg, QPoly_deg,
    resultant_P_Q, isUnit_iff_ne_zero]
  exact pow_ne_zero _ hB

theorem no_pole {L : Type*} [Field L] (u v x : L) (hB : B₀ u ≠ 0)
    (h : f u v x = 0) : Q x ≠ 0 := by
  intro hQ
  rw [f_eq, hQ, mul_zero, add_zero] at h
  obtain ⟨a, b, e⟩ := isCoprime_P_Q u hB
  have e' := congrArg (eval x) e
  simp [h, hQ] at e'

end BeyondBox.Icosahedron
