module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Canonical sections for the ninth-root surface
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

/-- Ray of a Newton subdivision. The numbers are the three orders
of the local coordinates on the surface germ. -/
structure Ray where
  a : ℕ
  b : ℕ
  c : ℕ
  nonzero : 1 ≤ a+b+c

def Ray.w (r : Ray) (l : ℕ) : ℕ := min (2*r.a) (min (l*r.b) (9*r.c))

/-- The vanishing supplied by the two fixed factors pays the full
adjunction discrepancy, including the integral unit at a primitive ray. -/
theorem ray_cost (r : Ray) {l : ℕ} (hl : l = 2 ∨ l = 3 ∨ l = 5) :
    4 * (r.w l + 1) ≤ 4 * (r.a + r.b + 2*r.c) + (if l = 5 then 3*r.b else 0) := by
  have ha : r.w l ≤ 2*r.a := min_le_left _ _
  have hb : r.w l ≤ l*r.b := (min_le_right _ _).trans (min_le_left _ _)
  have hc : r.w l ≤ 9*r.c := (min_le_right _ _).trans (min_le_right _ _)
  have h := r.nonzero
  rcases hl with rfl | rfl | rfl
  · simp only [show (2 : ℕ) ≠ 5 by decide, ↓reduceIte]
    omega
  · simp only [show (3 : ℕ) ≠ 5 by decide, ↓reduceIte]
    omega
  · simp only [↓reduceIte]
    by_cases h' : 3 ≤ r.b
    · omega
    have hb' : r.b = 0 ∨ r.b = 1 ∨ r.b = 2 := by omega
    rcases hb' with h₀ | h₀ | h₀ <;> omega

/-- A section of order `4m` is multiplied by Z to the power `4m`
and the quadratic branch factor to the power `3m`. -/
theorem pluricanonical (r : Ray) {l : ℕ} (hl : l = 2 ∨ l = 3 ∨ l = 5) (m : ℕ) :
    (4*m) * (r.w l + 1) ≤ (4*m) * (r.a + r.b + r.c) +
      (4*m) * r.c + (if l = 5 then 3*m*r.b else 0) := by
  have h := Nat.mul_le_mul_left m (ray_cost r hl)
  split_ifs at * <;> nlinarith

theorem free_degree (m : ℕ) : 4*m + 2*(3*m) + 2*m = 3*(4*m) := by omega

/-- The square of pairs of exponents in the free degree `2m`.
Coordinates are `D,U,Z`, which all have weight one. -/
def powers (m : ℕ) (x : Fin (m+1) × Fin (m+1)) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![x.1.val,x.2.val,2*m-x.1.val-x.2.val]

theorem powers_injective (m : ℕ) : Function.Injective (powers m) := by
  intro x y h
  have hu := DFunLike.congr_fun h 0
  have hv := DFunLike.congr_fun h 1
  simp [powers] at hu hv
  exact Prod.ext (Fin.ext hu) (Fin.ext hv)

theorem powers_degree (m : ℕ) (x : Fin (m+1) × Fin (m+1)) :
    ∑ i, powers m x i = 2*m := by
  simp [powers, Fin.sum_univ_succ]
  omega

open MvPolynomial

/-- Independence in the weighted coordinate ring. The relation is a
nonconstant polynomial in V over the three-variable coefficient ring. -/
theorem sections_independent {F : Type*} [Field F]
    (p : Polynomial (MvPolynomial (Fin 3) F)) (hp : p.degree ≠ 0)
    (z : MvPolynomial (Fin 3) F) (hz : z ≠ 0) (m : ℕ)
    (c : Fin (m+1) × Fin (m+1) → F)
    (h : AdjoinRoot.of p (z * ∑ i, monomial (powers m i) (c i)) = 0) :
    ∀ i, c i = 0 := by
  have hmul := AdjoinRoot.of.injective_of_degree_ne_zero hp
    (h.trans (map_zero _).symm)
  have hs := (mul_eq_zero.mp hmul).resolve_left hz
  intro i
  have hi := congrArg (fun q : MvPolynomial (Fin 3) F => q.coeff (powers m i)) hs
  simpa [coeff_sum,coeff_monomial,(powers_injective m).eq_iff] using hi

theorem quadratic_growth (m : ℕ) :
    (4*m)^2 ≤ 16 * Fintype.card (Fin (m+1) × Fin (m+1)) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  nlinarith

/-- A diagonal action of order nine accumulates the required age from
one nontrivial weight on each factor. -/
theorem age_nine (x y : Fin 9 → ℕ) (h : ∀ i, x i ≠ 0 ∨ y i ≠ 0) :
    9 ≤ ∑ i, (x i + y i) := by
  calc
    _ = ∑ _ : Fin 9, (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => by have := h i; omega

end BeyondBox.WeightedDiagonal
