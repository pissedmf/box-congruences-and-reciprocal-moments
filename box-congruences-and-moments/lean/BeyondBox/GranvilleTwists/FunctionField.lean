module

public import BeyondBox.GranvilleTwists.Pullback
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# A product square on a degree-one graph forces constant scaling
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- Cancellation of the denominator uses only squarefreeness of the
first polynomial. If the second degree is at most one higher, the
numerator must be constant as well. -/
theorem constant_square {p q r s : ℚ[X]} (hp : Squarefree p)
    (hq : q.natDegree ≤ p.natDegree + 1) (hr : r ≠ 0)
    (hrs : IsCoprime r s) (h : q*s^2 = p*r^2) :
    ∃ c : ℚ, c ≠ 0 ∧ q = p * C (c^2) := by
  have hc : IsCoprime (r^2) (s^2) := hrs.pow
  have hs : s^2 ∣ p := hc.symm.dvd_of_dvd_mul_right (by rw [← h]; exact dvd_mul_left _ _)
  have hu : IsUnit s := hp s (by rwa [← sq])
  have hd : p.natDegree + 2*r.natDegree ≤ q.natDegree := by
    rw [← natDegree_pow,← natDegree_mul hp.ne_zero (pow_ne_zero _ hr),← h]
    exact natDegree_mul_le.trans (by rw [natDegree_pow,natDegree_eq_zero_of_isUnit hu]; simp)
  have he := eq_C_of_natDegree_eq_zero (show r.natDegree = 0 by omega)
  have h₁ : r.coeff 0 ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact hr he
  obtain ⟨v,hv,hv'⟩ := Polynomial.isUnit_iff.mp hu
  refine ⟨r.coeff 0/v,div_ne_zero h₁ hv.ne_zero,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hu.ne_zero)
  rw [he] at h
  rw [h,← hv',mul_assoc,← map_pow C (r.coeff 0) 2,← map_pow C v 2,← map_mul,div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne_zero)]

abbrev ratMap := algebraMap ℚ[X] (RatFunc ℚ)

/-- The geometric input on a graph is just a nonzero square root of
the product of the two forms in the rational function field. -/
def ProductSquare (p q : ℚ[X]) : Prop :=
  ∃ z : RatFunc ℚ, z ≠ 0 ∧ z^2 = ratMap p * ratMap q

theorem ProductSquare.ratio {p q : ℚ[X]} (h : ProductSquare p q) (hp : p ≠ 0) :
    ∃ r s : ℚ[X], r ≠ 0 ∧ IsCoprime r s ∧ q*s^2 = p*r^2 := by
  obtain ⟨z,hz,h⟩ := h
  have hp' : ratMap p ≠ 0 := RatFunc.algebraMap_ne_zero hp
  let y := z / ratMap p
  have he : ratMap q = ratMap p * y^2 := by
    unfold y
    rw [div_pow,h,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hp')]
    ring
  refine ⟨y.num,y.denom,RatFunc.num_ne_zero (div_ne_zero hz hp'),
    RatFunc.isCoprime_num_denom y,?_⟩
  apply RatFunc.algebraMap_injective ℚ
  change ratMap _ = ratMap _
  rw [map_mul,map_mul,map_pow,map_pow,he]
  have hn : ratMap y.num = y * ratMap y.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero y.denom_ne_zero)).mp y.num_div_denom
  rw [hn,mul_pow,mul_assoc]

theorem ProductSquare.scales {p q : ℚ[X]} (h : ProductSquare p q) (hp : Squarefree p)
    (hq : q.natDegree ≤ p.natDegree + 1) : ∃ c : ℚ, c ≠ 0 ∧ q = p * C (c^2) := by
  obtain ⟨r,s,hr,hrs,he⟩ := h.ratio hp.ne_zero
  exact constant_square hp hq hr hrs he

end BeyondBox.GranvilleTwists
