module

public import BeyondBox.SquareAlgebra.Prime
public import BeyondBox.SquareAlgebra.Local
public import BeyondBox.SquareAlgebra.Box
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Int.Basic

/-!
# A specialization with prescribed square 11²
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

open Icosahedron Polynomial

def g {K : Type*} [CommRing K] (y : K) : K :=
  y^5 + 19*y^4 - 1288*y^3 - 13193*y^2 + 397593*y - 1681925

def G : ℤ[X] := g X

theorem g_scaled {K : Type*} [CommRing K] (y : K) : g y = scaled 7 19 (-13193) y := by
  unfold g scaled
  ring

theorem G_monic : G.Monic := by
  unfold G g
  monicity!

theorem G_degree : G.natDegree = 5 := by
  unfold G g
  compute_degree!

theorem G_two : G.map (Int.castRingHom (ZMod 2)) = X^5 + X^4 + X^2 + X + 1 := by
  simp only [G, g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  reduce_mod_char

theorem G_irreducible : Irreducible G :=
  Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) G G_monic
    (by rw [G_two]; exact irreducible_five)

theorem G_irreducible_rat : Irreducible (G.map (algebraMap ℤ ℚ)) :=
  (IsPrimitive.irreducible_iff_irreducible_map_fraction_map G_monic.isPrimitive).mp G_irreducible

theorem real_roots : FiveRoots g := by
  apply five_of_signs (g := g) (by unfold g; fun_prop)
    (a := -36) (b := -30) (c := 0) (d := 8) (e := 12) (f := 30) <;> norm_num [g]

theorem branch : -R 7 19 (-13193) = (n : ℤ) * (11 : ℤ)^2 := by decide

theorem denominator : J (7 : ℤ) 19 = 18438569 := by decide

theorem units : Nat.Coprime (7 * 18438569) (11*n) := by decide

theorem small : SmallPattern 7 19 (-13193) :=
  small_pattern (by decide) (by decide) (by decide) (by decide)

theorem simple_at_eleven : Rv (7 : ZMod 11) 19 (-13193) ≠ 0 := by decide

theorem exact_two : (11 : ℤ)^2 ∣ R 7 19 (-13193) ∧ ¬ (11 : ℤ)^3 ∣ R 7 19 (-13193) := by
  decide

theorem exact_one (p : ℕ) (hp : p.Prime) (h : p ∣ n) :
    (p : ℤ) ∣ R 7 19 (-13193) ∧ ¬ (p : ℤ)^2 ∣ R 7 19 (-13193) := by
  rw [factorization, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 31 by norm_num),
    Nat.prime_dvd_prime_iff_eq hp large_prime] at h
  rcases h with rfl | rfl <;> decide

theorem all_cases (p : ℕ) (hp : p.Prime) : LocalCase 7 19 (-13193) n 11 p := by
  apply local_case hp _ _ branch n_squarefree (show Nat.Prime 11 by norm_num).squarefree (by decide)
  · intro h
    have hlo := hp.two_le
    interval_cases p <;> decide
  · intro h
    rw [← dvd_neg, branch] at h
    have ht : p ∣ n * 11^2 := by exact_mod_cast h
    have h' : p ∣ 11 * n := hp.dvd_mul.mpr ((hp.dvd_mul.mp ht).symm.imp_left hp.dvd_of_dvd_pow)
    rw [denominator]
    intro he
    have he' : p ∣ 7 * 18438569 := by exact_mod_cast he
    exact hp.not_dvd_one (by simpa [units.gcd_eq_one] using Nat.dvd_gcd he' h')

end BeyondBox.SquareAlgebra.Example
