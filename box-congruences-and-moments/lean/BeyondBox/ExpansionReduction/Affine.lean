module

public import BeyondBox.ExpansionReduction.Base
public import Mathlib.Algebra.Polynomial.EraseLead

/-!
# Slope and intercept on a separated row
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {P Q : K[X]} {e : ℕ} {a b c : K}

lemma shift_degree (Q : K[X]) (b : K) : (Q.comp (X+C b)).natDegree = Q.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

lemma shift_high {n : ℕ} (h : Q.natDegree ≤ n) (b : K) :
    (Q.comp (X+C b)).coeff n = Q.coeff n := by
  rcases h.eq_or_lt with he | he
  · subst n
    have hl := leadingCoeff_comp (p := Q) (q := X+C b) (by simp)
    rw [leadingCoeff_X_add_C, one_pow, mul_one] at hl
    rw [← shift_degree Q b, coeff_natDegree, hl, shift_degree, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (show (Q.comp (X+C b)).natDegree < n by
      rw [shift_degree]; exact he), coeff_eq_zero_of_natDegree_lt he]

lemma shift_next (hq : Q.natDegree = e) (he : 0 < e) (b : K) :
    (Q.comp (X+C b)).coeff (e-1) = Q.coeff (e-1) + Q.leadingCoeff * (b * e) := by
  have h := congrArg (fun T : K[X] => (T.comp (X+C b)).coeff (e-1))
    (eraseLead_add_C_mul_X_pow Q)
  change ((Q.eraseLead + C Q.leadingCoeff * X ^ Q.natDegree).comp (X+C b)).coeff (e-1) =
    (Q.comp (X+C b)).coeff (e-1) at h
  rw [← h, add_comp, coeff_add, shift_high (by simpa [hq] using eraseLead_natDegree_le Q),
    eraseLead_coeff_of_ne (e-1) (by omega), mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul,
    coeff_X_add_C_pow, hq, show e-(e-1)=1 by omega, pow_one, Nat.choose_symm he,
    Nat.choose_one_right]

lemma affine_next (hq : Q.natDegree = e) (he : 0 < e) (a b : K) :
    (Q.comp (C a * X + C b)).coeff (e-1) =
      (Q.coeff (e-1) + Q.leadingCoeff * (b * e)) * a^(e-1) := by
  have hh := comp_assoc Q (X+C b) (C a * X)
  rw [add_comp, X_comp, C_comp] at hh
  rw [← hh, comp_C_mul_X_coeff, shift_next hq he]

lemma affine_slope (hq : Q.natDegree = e) (ha : a ≠ 0) (b : K) :
    (Q.comp (C a * X + C b)).leadingCoeff = a^e * Q.leadingCoeff := by
  have hd : (C a * X + C b).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by
      rw [natDegree_C_mul_X _ ha, natDegree_C]; decide), natDegree_C_mul_X _ ha]
  have hlead : (C a * X + C b).leadingCoeff = a := by
    rw [leadingCoeff, hd, coeff_add, coeff_C_mul, coeff_X_one,
      coeff_C_of_ne_zero (by decide), mul_one, add_zero]
  rw [leadingCoeff_comp (by omega), hq, hlead, mul_comm]

lemma affine_intercept_unique (hq : Q.natDegree = e) (he : 0 < e)
    (hc : (e : K) ≠ 0) (ha : a ≠ 0) (h : Q.comp (C a*X+C b) = Q.comp (C a*X+C c)) :
    b = c := by
  have h0 : Q.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (he.trans_eq hq.symm))
  have hh := congrArg (fun T : K[X] => T.coeff (e-1)) h
  simp only [affine_next hq he] at hh
  exact mul_right_cancel₀ hc (mul_left_cancel₀ h0
    (add_left_cancel (mul_right_cancel₀ (pow_ne_zero _ ha) hh)))

/-- All rational affine identifications of two rows. -/
def lines [Fintype K] (P Q : K[X]) : Finset (K × K) :=
  univ.filter fun ℓ => ℓ.1 ≠ 0 ∧ P = Q.comp (C ℓ.1 * X + C ℓ.2)

lemma mem_lines [Fintype K] {ℓ : K × K} :
    ℓ ∈ lines P Q ↔ ℓ.1 ≠ 0 ∧ P = Q.comp (C ℓ.1 * X + C ℓ.2) := by
  simp [lines]

lemma lines_slope [Fintype K] (hq : Q.natDegree = e)
    {ℓ : K × K} (h : ℓ ∈ lines P Q) :
    ℓ.1 ≠ 0 ∧ ℓ.1^e * Q.leadingCoeff = P.leadingCoeff := by
  obtain ⟨ha, hh⟩ := mem_lines.mp h
  exact ⟨ha, by rw [hh, affine_slope hq ha]⟩

end BeyondBox.ExpansionReduction
