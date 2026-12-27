module

public import BoxMoments.Discrepancy.Chart
public import Mathlib.Tactic.Linarith

/-!
# The Jacobian along an ideal of equal coordinates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open BoxMoments.Discrepancy Matrix

variable {n r a : ℕ}

namespace Wedge

variable (P : Prime) (D : Fin n → Derivation ℚ P.R P.R)
    (f : Fin n → Factor P.R)

/-- Replace a difference vanishing at the divisor by its local
factorization into a power of a parameter and a unit. -/
def equation : Factor P.R → P.R
  | .ordinary x => x
  | .log m u => P.t ^ m * (u : P.R)

def factor : Factor P.R → P.R
  | .ordinary _ => 1
  | .log m u => P.t ^ m * (u : P.R)

def localUnit : Factor P.R → P.R
  | .ordinary _ => 1
  | .log _ u => (u : P.R)

def ordinary : Matrix (Fin n) (Fin n) P.K :=
  Matrix.of fun i j => P.φ (D j (equation P (f i)))

theorem single (i j : Fin n) :
    P.φ (D j (equation P (f i))) =
      P.φ (factor P (f i)) * (jac P.φ D P.t f) i j := by
  change _ = _ * pull P.φ (D j) P.t (f i)
  cases f i with
  | ordinary x => simp [equation, factor, pull]
  | log m u =>
    have hn : P.φ (P.t ^ m * (u : P.R)) ≠ 0 := by
      rw [map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero _ P.nonzero) (u.isUnit.map P.φ).ne_zero
    exact (mul_div_cancel₀ _ hn).symm

theorem determinant :
    (ordinary P D f).det =
      (∏ i, P.φ (factor P (f i))) * (jac P.φ D P.t f).det := by
  rw [← Matrix.det_mul_column]
  congr 1
  exact Matrix.ext (single P D f)

/-- Extraction of all the row factors costs at most one order in total,
even when several rows vanish to higher order along the divisor. -/
theorem clear_one :
    ∃ z : P.R, P.φ P.t * (ordinary P D f).det =
      (P.φ P.t) ^ (∑ i, order (f i)) * P.φ z := by
  obtain ⟨w,hw⟩ := at_boundary P.φ D P.t f P.nonzero
  have he (i : Fin n) : P.φ (factor P (f i)) =
      P.φ P.t ^ order (f i) * P.φ (localUnit P (f i)) := by
    cases f i <;> simp [factor,order,localUnit]
  refine ⟨(∏ i, localUnit P (f i)) * w, ?_⟩
  rw [determinant]
  simp_rw [he]
  rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod, ← hw]
  ring

theorem ordinary_order {j : ℤ} (u : P.Rˣ)
    (hv : P.v (P.φ u * (ordinary P D f).det) = ↑j) :
    ((∑ i, order (f i) : ℕ) : ℤ) ≤ 1 + j := by
  obtain ⟨z,hz⟩ := clear_one P D f
  rw [P.times_unit] at hv
  have he := congrArg P.v hz
  rw [AddValuation.map_mul, P.parameter, hv, AddValuation.map_mul, P.parameter_pow,
    ← WithTop.coe_one, ← WithTop.coe_add] at he
  rw [← WithTop.coe_le_coe (α := ℤ), he]
  exact le_add_of_nonneg_right (P.regular _)

theorem order_sum (S : Finset (Fin n)) (hs : S.card = r + 1)
    (hm : ∀ i ∈ S, a ≤ order (f i)) : (r + 1) * a ≤ ∑ i, order (f i) := by
  calc
    _ = ∑ _i ∈ S, a := by rw [sum_const, smul_eq_mul, hs]
    _ ≤ ∑ i ∈ S, order (f i) := sum_le_sum hm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

end Wedge

/-- The multiplicity is taken on the complement of the product boundary,
and is set to zero on divisors over that boundary. For a positive
multiplicity the chart singles out r+1 of the ordinary coordinates.
Here the number of slots is r+2. -/
inductive Reading (r : ℕ) : ℕ → ℤ → Prop
  | uncharged {P : Prime} {J : P.K} {j : ℤ}
      (h : Chart P 0 false J) (hv : P.v J = ↑j) : Reading r 0 j
  | differences {P : Prime} {n a : ℕ} {j : ℤ}
      (D : Fin n → Derivation ℚ P.R P.R) (f : Fin n → Factor P.R)
      (u : P.Rˣ) (hv : P.v (P.φ u * (Wedge.ordinary P D f).det) = ↑j)
      (S : Finset (Fin n)) (hs : S.card = r + 1)
      (ha : 0 < a) (hm : ∀ i ∈ S, a ≤ order (f i)) : Reading r a j

theorem Reading.charge {j : ℤ} (h : Reading r a j) : (r : ℤ) * a ≤ j := by
  cases h with
  | uncharged h hv => simpa using h.coefficient _ hv
  | @differences P n a j D f u hv S hs ha hm =>
    have h₁ := Wedge.ordinary_order P D f u hv
    have h₂ : ((r:ℤ) + 1) * a ≤ ((∑ i, order (f i) : ℕ) : ℤ) := by
      exact_mod_cast Wedge.order_sum P f S hs hm
    have ha' : 1 ≤ (a : ℤ) := by exact_mod_cast ha
    linarith

end BeyondBox.SquareTail
