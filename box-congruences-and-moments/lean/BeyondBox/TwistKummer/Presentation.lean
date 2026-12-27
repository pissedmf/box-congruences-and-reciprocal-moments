module

public import BeyondBox.TwistKummer.Odd
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Order.Filter.Cofinite

/-!
# Fixed rational formulas for a regular chart of a binary cover
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter
open scoped Classical

namespace BeyondBox.TwistKummer

/-- Coordinates of a rational function on the base. -/
structure RationalMap where
  num : Polynomial ℚ
  den : Polynomial ℚ
  den_ne : den ≠ 0

def RationalMap.degree (r : RationalMap) : ℕ := max r.num.natDegree r.den.natDegree

def RationalMap.At (r : RationalMap) (t u : ℚ) : Prop :=
  r.den.eval t ≠ 0 ∧ r.num.eval t = u * r.den.eval t

theorem RationalMap.unique (r : RationalMap) {t u v : ℚ}
    (hu : r.At t u) (hv : r.At t v) : u = v :=
  mul_right_cancel₀ hu.1 (hu.2.symm.trans hv.2)

/-- The branch at infinity, if present, has multiplicity exactly one.
The binary form is evaluated on the canonical primitive representative. -/
structure BinaryForm (g : ℕ) where
  poly : Polynomial ℤ
  reduced : Squarefree (poly.map (Int.castRingHom ℚ))
  degree : poly.natDegree = 2*g+1 ∨ poly.natDegree = 2*g+2

def BinaryForm.value {g : ℕ} (F : BinaryForm g) (a b : ℤ) : ℤ :=
  ∑ j ∈ F.poly.support, F.poly.coeff j * a^j * b^(2*g+2-j)

/-- All functions, including the square factor cleared in f(x₁),
are fixed before any height or twist cutoff is applied. -/
structure Presentation (g : ℕ) (I : Type*) where
  binary : BinaryForm g
  x : Option I → RationalMap
  z : I → RationalMap
  scale : RationalMap
  coprime : ∀ i, IsCoprime (x i).num (x i).den
  degrees : ∀ i, 0 < (x i).degree

/-- Every canonical rational representative scales the dehomogenized
value by exactly its denominator to the even degree. -/
theorem BinaryForm.evaluate {g : ℕ} (F : BinaryForm g) (t : ℚ) :
    (F.value t.num t.den : ℚ) =
      (F.poly.map (Int.castRingHom ℚ)).eval t * (t.den:ℚ)^(2*g+2) := by
  rw [BinaryForm.value, eval_map, eval₂_eq_sum, Polynomial.sum_def, sum_mul]
  push_cast
  refine sum_congr rfl fun i hi ↦ ?_
  have hl : i ≤ 2*g+2 := (le_natDegree_of_mem_supp i hi).trans (by
    rcases F.degree with h | h <;> omega)
  have hd : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have hm : (t.num:ℚ) = t * (t.den:ℚ) := (div_eq_iff hd).mp t.num_div_den
  have hp : (t.den:ℚ)^i * (t.den:ℚ)^(2*g+2-i) = (t.den:ℚ)^(2*g+2) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  rw [hm, mul_pow, mul_assoc, mul_assoc, hp]
  simp [mul_assoc]

namespace Presentation

variable {g : ℕ} {I : Type*} {f : ℚ → ℚ} (Q : Presentation g I)

def At (t : ℚ) (v : ChartValue f I) : Prop :=
  v.F = Q.binary.value t.num t.den ∧ Q.scale.At t (v.scale * (t.den:ℚ)^(g+1)) ∧
  (∀ i, (Q.x i).At t (v.x i)) ∧ (∀ i, (Q.z i).At t (v.z i))

def Regular (U : Set (ChartValue f I)) : Prop :=
  (∀ v ∈ U, ∃ t : ℚ, Q.At t v) ∧ (∀ᶠ t in cofinite, ∃ v ∈ U, Q.At t v)

theorem unique {t : ℚ} {v w : ChartValue f I} (h : Q.At t v) (h' : Q.At t w) :
    v = w := by
  have hv := h.1.trans h'.1.symm
  have hden : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have hs := mul_right_cancel₀ (pow_ne_zero (g+1) hden) (Q.scale.unique h.2.1 h'.2.1)
  have hx : v.x = w.x := funext fun i ↦ (Q.x i).unique (h.2.2.1 i) (h'.2.2.1 i)
  have hz : v.z = w.z := funext fun i ↦ (Q.z i).unique (h.2.2.2 i) (h'.2.2.2 i)
  cases v
  cases w
  simp only [ChartValue.mk.injEq]
  exact ⟨hx, hz, hv, hs⟩

end Presentation

end BeyondBox.TwistKummer
