module

public import BeyondBox.SquareAlgebra.Reduction
public import BeyondBox.Icosahedron.Weighted
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The branch cubic over a prime and its square
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Polynomial

variable {K : Type*} [CommRing K]

/-- Partial derivative in the cubic variable. -/
def Rv (d u v : K) : K := R₁ d u + 2 * R₂ d u * v - 81 * v ^ 2

theorem R_translate (d u v t : K) :
    R d u (v + t) = R d u v + t * Rv d u v + t ^ 2 * (R₂ d u - 81 * v - 27 * t) := by
  rw [R_cubic, R_cubic]
  unfold Rv
  ring

theorem RPoly_degree [IsDomain K] (d u : K) (h : (3 : K) ≠ 0) : (RPoly d u).natDegree = 3 := by
  have h27 : (-27 : K) ≠ 0 := by
    rw [show (-27 : K) = -(3 ^ 3) by ring]
    exact neg_ne_zero.mpr (pow_ne_zero _ h)
  rw [show RPoly d u =
      C (-27) * X ^ 3 + C (R₂ d u) * X ^ 2 + C (R₁ d u) * X + C (R₀ d u) by
    rw [RPoly_cubic, map_neg, map_ofNat]
    ring]
  exact natDegree_cubic h27

theorem roots_card_field [IsDomain K] (d u : K) (h : (3 : K) ≠ 0) (S : Finset K)
    (hS : ∀ v ∈ S, R d u v = 0) : S.card ≤ 3 := by
  have hn : RPoly d u ≠ 0 := by
    intro e
    have := RPoly_degree d u h
    simp [e] at this
  apply le_trans (card_le_degree_of_subset_roots (p := RPoly d u) ?_) (RPoly_degree d u h).le
  intro x hx
  exact (mem_roots hn).mpr (by rw [IsRoot, eval_RPoly]; exact hS x hx)

variable {p : ℕ}

@[simp] theorem reduce_R (d u v : ZMod (p ^ 2)) :
    reduce p (R d u v) = R (reduce p d) (reduce p u) (reduce p v) := by
  simp [R, map_ofNat]

@[simp] theorem reduce_Rv (d u v : ZMod (p ^ 2)) :
    reduce p (Rv d u v) = Rv (reduce p d) (reduce p u) (reduce p v) := by
  simp [Rv, R₁, R₂, map_ofNat]

@[simp] theorem reduce_J (d u : ZMod (p ^ 2)) :
    reduce p (J d u) = J (reduce p d) (reduce p u) := by
  simp [J, map_ofNat]

variable [Fact p.Prime]

theorem R_add_step (d u v : ZMod (p ^ 2)) (t : ZMod p) :
    R d u (v + step p t) = R d u v +
      step p (t * Rv (reduce p d) (reduce p u) (reduce p v)) := by
  rw [R_translate, step_sq, zero_mul, add_zero, step_mul, reduce_Rv]

theorem unique_R_lift_of_simple (d u : ZMod (p ^ 2)) (v : ZMod p)
    (hv : R (reduce p d) (reduce p u) v = 0)
    (hs : Rv (reduce p d) (reduce p u) v ≠ 0) :
    ∃! x, reduce p x = v ∧ R d u x = 0 := by
  obtain ⟨y, rfl⟩ := reduce_surjective p v
  exact unique_lift (F := R d u) y (by rw [reduce_R, hv]) hs (R_add_step d u y)

theorem two_ne_zero (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

theorem three_ne_zero (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

theorem exists_branch_unit (hp : 5 ≤ p) (d u : ZMod p) : ∃ v, R d u v ≠ 0 := by
  by_contra h
  have h := fun v => not_not.mp (not_exists.mp h v)
  have hcard := roots_card_field d u (three_ne_zero hp) univ (fun v _ => h v)
  rw [card_univ, ZMod.card] at hcard
  omega

end BeyondBox.SquareAlgebra
