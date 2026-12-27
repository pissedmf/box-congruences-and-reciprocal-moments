module

public import BeyondBox.PellGaps.Orbit
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Quadratic integer coordinates of normalized cyclotomic evaluations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Polynomial

namespace Orbit
variable (P : Orbit)

/-- The elementary coefficient test for membership in the quadratic order. -/
def inOrder (x : ℝ) : Prop := ∃ a b : ℤ, x = a + P.s * b

theorem inOrder_int (a : ℤ) : P.inOrder a := ⟨a,0,by simp⟩

theorem inOrder_add {x y : ℝ} (hx : P.inOrder x) (hy : P.inOrder y) : P.inOrder (x + y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c,b+d,by push_cast; ring⟩

theorem inOrder_mul {x y : ℝ} (hx : P.inOrder x) (hy : P.inOrder y) : P.inOrder (x * y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a*c + P.d*b*d,a*d + b*c,?_⟩
  push_cast
  linear_combination (b : ℝ) * d * P.s_sq

theorem inOrder_neg {x : ℝ} (hx : P.inOrder x) : P.inOrder (-x) := by
  obtain ⟨a,b,rfl⟩ := hx
  exact ⟨-a,-b,by push_cast; ring⟩

theorem inOrder_abs {x : ℝ} (hx : P.inOrder x) : P.inOrder |x| := by
  rcases le_total 0 x with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    exact P.inOrder_neg hx

theorem inOrder_pow {x : ℝ} (hx : P.inOrder x) (n : ℕ) : P.inOrder (x ^ n) := by
  induction n with
  | zero => simpa using P.inOrder_int 1
  | succ n ih => rw [pow_succ]; exact P.inOrder_mul ih hx

theorem inOrder_eval {x : ℝ} (hx : P.inOrder x) (p : ℤ[X]) :
    P.inOrder (eval₂ (Int.castRingHom ℝ) x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add]
    exact P.inOrder_add hp hq
  | monomial n a =>
    rw [eval₂_monomial]
    exact P.inOrder_mul (P.inOrder_int a) (P.inOrder_pow hx n)

theorem inOrder_rational {x : ℝ} (hx : P.inOrder x) {u v : ℤ} (hu : u ≠ 0)
    (he : x * u = v) : ∃ a : ℤ, x = (a : ℝ) := by
  obtain ⟨a,b,rfl⟩ := hx
  have hb : b = 0 := by
    by_contra h
    have hi : Irrational P.s := irrational_sqrt_intCast_iff.mpr ⟨P.d_nonsquare, P.d_pos.le⟩
    apply (hi.mul_intCast (mul_ne_zero h hu)).ne_int (v - a*u)
    push_cast
    linarith
  exact ⟨a,by simp [hb]⟩

/-- At the negative argument we obtain factors of X, and at the positive one of Y. -/
def point (plus : Bool) (h : ℕ) : ℝ := if plus then -(P.E ^ h) ^ 2 else (P.E ^ h) ^ 2

def raw (plus : Bool) (h d : ℕ) : ℝ :=
  ((P.E ^ h)⁻¹) ^ d.totient *
    eval₂ (Int.castRingHom ℝ) (P.point plus h) (cyclotomic d ℤ)

theorem raw_inOrder (plus : Bool) (h d : ℕ) : P.inOrder (P.raw plus h d) := by
  have hi : P.inOrder (P.E ^ h)⁻¹ := by
    refine ⟨P.X h,-P.Y h,?_⟩
    rw [P.inverse, Int.cast_neg]
    ring
  have he := P.inOrder_pow (show P.inOrder (P.E ^ h) from ⟨P.X h,P.Y h,P.power h⟩) 2
  refine P.inOrder_mul (P.inOrder_pow hi _) (P.inOrder_eval ?_ _)
  cases plus
  · exact he
  · exact P.inOrder_neg he

theorem prod_raw (plus : Bool) (h : ℕ) {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, P.raw plus h d = ((P.E ^ h)⁻¹)^n * (P.point plus h ^ n - 1) := by
  simp only [raw, prod_mul_distrib, prod_pow_eq_pow_sum, Nat.sum_totient]
  have hpoly := congrArg (eval₂RingHom (Int.castRingHom ℝ) (P.point plus h))
    (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  rw [map_prod, map_sub, map_pow, map_one] at hpoly
  simp only [coe_eval₂RingHom, eval₂_X] at hpoly
  rw [hpoly]

end Orbit
end BeyondBox.PellGaps
