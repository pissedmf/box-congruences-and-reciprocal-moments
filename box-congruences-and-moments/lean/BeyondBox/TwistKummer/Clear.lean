module

public import BeyondBox.TwistKummer.Presentation
public import BeyondBox.TwistKummer.Heights
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Clearing the square factor in a rational family on a cubic
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter
open scoped Classical

namespace BeyondBox.TwistKummer

open scoped nonZeroDivisors

/-- A genus-one curve admits no nonconstant rational map from the line.
This version applies directly to the polynomial identity obtained by
clearing the fourth power of the denominator. -/
def NoLine (A B : ℤ) : Prop :=
  ∀ r : RationalMap, IsCoprime r.num r.den → 0 < r.degree →
    ∀ L : Polynomial ℚ, ∀ c : ℚ,
      L^2 * C c ≠ r.den * (r.num^3 + C (A:ℚ)*r.num*r.den^2 + C (B:ℚ)*r.den^3)

theorem integral_square_multiple (D : Polynomial ℚ) :
    ∃ b : ℚ, b ≠ 0 ∧ ∃ P : Polynomial ℤ,
      P.map (Int.castRingHom ℚ) = C (b^2) * D := by
  obtain ⟨a, ha, h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ D
  have ha' : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  refine ⟨a, by exact_mod_cast ha', C a * IsLocalization.integerNormalization ℤ⁰ D, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C]
  change C (a:ℚ) * ((IsLocalization.integerNormalization ℤ⁰ D).map
    (algebraMap ℤ ℚ)) = _
  rw [h, zsmul_eq_mul, map_pow, map_intCast]
  ring

/-- A fixed binary form and a rational scale, including the possible
simple branch at infinity. -/
theorem clear_cubic {A B : ℤ} (h : NoLine A B) (r : RationalMap)
    (hc : IsCoprime r.num r.den) (hr : 0 < r.degree) :
    ∃ g : ℕ, ∃ F : BinaryForm g, ∃ s : RationalMap,
      ∀ t x : ℚ, r.At t x → ∃ z : ℚ, s.At t z ∧
        cubic A B x = (F.poly.map (Int.castRingHom ℚ)).eval t * z ^ 2 := by
  obtain ⟨L, D, he, hd⟩ := exists_sq_mul_squarefree
    (r.den * (r.num^3 + C (A:ℚ)*r.num*r.den^2 + C (B:ℚ)*r.den^3))
  have hD : D.natDegree ≠ 0 := by
    intro hz
    exact h r hc hr L (D.coeff 0) (by rwa [← eq_C_of_natDegree_eq_zero hz])
  obtain ⟨b, hb, P, hp⟩ := integral_square_multiple D
  have hu := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hb))
  have hs : Squarefree (P.map (Int.castRingHom ℚ)) := by
    rw [hp]
    exact (associated_unit_mul_right D _ hu).squarefree_iff.mp hd
  have hdeg : P.natDegree = D.natDegree := by
    rw [← natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from
      Int.cast_injective) P, hp, natDegree_C_mul (pow_ne_zero 2 hb)]
  let g := (P.natDegree - 1)/2
  let F : BinaryForm g := ⟨P, hs, by
    unfold g
    omega⟩
  let s : RationalMap := ⟨L, C b * r.den^2, mul_ne_zero
    (Polynomial.C_ne_zero.mpr hb) (pow_ne_zero _ r.den_ne)⟩
  refine ⟨g, F, s, ?_⟩
  intro t x hx
  have hn := hx.1
  have hbn := mul_ne_zero hb (pow_ne_zero 2 hn)
  refine ⟨L.eval t / (b*(r.den.eval t)^2), ?_, ?_⟩
  · unfold RationalMap.At
    dsimp only [s]
    rw [eval_mul, eval_C, eval_pow]
    exact ⟨hbn, (div_mul_cancel₀ _ hbn).symm⟩
  · change cubic A B x = (P.map (Int.castRingHom ℚ)).eval t * _
    rw [hp, eval_mul, eval_C]
    have hm := congrArg (Polynomial.eval t) he
    simp only [eval_add, eval_mul, eval_pow, eval_C, hx.2] at hm
    unfold cubic
    have hh : L.eval t ^ 2 * D.eval t =
        (x^3 + (A:ℚ)*x + B) * r.den.eval t ^ 4 := hm.trans (by ring)
    calc
      _ = L.eval t ^ 2 * D.eval t / r.den.eval t ^ 4 := by
        rw [hh, mul_div_cancel_right₀ _ (pow_ne_zero 4 hn)]
      _ = _ := by field_simp

end BeyondBox.TwistKummer
