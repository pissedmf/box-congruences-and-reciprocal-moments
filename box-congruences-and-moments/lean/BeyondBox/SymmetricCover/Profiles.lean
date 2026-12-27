module

public import BeyondBox.SymmetricCover.Good
public import BeyondBox.BranchFactors.Euler
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.FieldSimp

/-!
# Branch indices, root counts and the actual good-prime formula
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SymmetricCover

def inertiaThree : Pattern 6 where
  cycles := 2
  e := fun _ => 3
  pos := fun _ => by decide
  moves := ⟨0, by decide⟩
  total := by simp

def inertiaTwo : Pattern 6 where
  cycles := 3
  e := fun _ => 2
  pos := fun _ => by decide
  moves := ⟨0, by decide⟩
  total := by simp

theorem index_A : inertiaThree.index = 4 := by decide

theorem index_D : inertiaTwo.index = 3 := by decide

theorem power_A : inertiaThree.powerIndex = indexThree := by
  funext k
  have hg : Nat.gcd 3 k = Nat.gcd (k % 3) 3 := Nat.gcd_rec _ _
  simp only [Pattern.powerIndex, inertiaThree, indexThree, hg]
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h <;>
    rw [h] <;> decide

theorem power_D : inertiaTwo.powerIndex = indexTwo := by
  funext k
  have hg : Nat.gcd 2 k = Nat.gcd (k % 2) 2 := Nat.gcd_rec _ _
  simp only [Pattern.powerIndex, inertiaTwo, indexTwo, hg]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> decide

/-- The two rational points and one quadratic Galois orbit. -/
def explicitData : BranchData (Fin 3) 6 14 where
  degree := fun i => if i = 2 then 2 else 1
  pos := fun i => by split <;> decide
  cycle := fun i => if i = 2 then inertiaTwo else inertiaThree
  riemannHurwitz := by norm_num [Fin.sum_univ_three, index_A, index_D]
  hyperbolic := by decide

def rootCounts (r : ℕ) (i : Fin 3) := if i = 2 then r else 1

theorem profile_integral {p : ℝ} (hp : 1 < p) (r : ℕ) :
    goodIntegral p (1 / 7) explicitData.cycle (rootCounts r) =
      good ((r : ℝ) - 1) (localX p) := by
  have he : p ^ (-2 : ℝ) = p⁻¹ ^ 2 := by
    rw [Real.rpow_neg (by linarith : 0 ≤ p), inv_pow]
    norm_num
  rw [← good_factor hp]
  simp only [goodIntegral, explicitData, rootCounts, Fin.sum_univ_three]
  norm_num [he, index_A, index_D, power_A, power_D, branchSeries, excess, correction]
  exact Or.inl (by ring)

/-- The coordinate 2u/v identifies the roots of D with square roots of 31. -/
def rootsEquiv {K : Type*} [Field K] (h : (2 : K) ≠ 0) :
    {x : K // 4 * x ^ 2 = 31} ≃ {y : K // y ^ 2 = 31} where
  toFun x := ⟨2 * x.1, by rw [mul_pow, show (2 : K) ^ 2 = 4 by ring, x.2]⟩
  invFun y := ⟨y.1 / 2, by rw [div_pow, y.2]; field_simp; ring⟩
  left_inv x := Subtype.ext (by dsimp; field_simp)
  right_inv y := Subtype.ext (by dsimp; field_simp)

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

def quadraticRoots (p : ℕ) [NeZero p] : ℕ :=
  {x : ZMod p | x ^ 2 = (31 : ℤ)}.toFinset.card

theorem profile_character {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    goodIntegral p (1 / 7) explicitData.cycle (rootCounts (quadraticRoots p)) =
      good (legendreSym p 31) (localX p) := by
  have h : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have he : (quadraticRoots p : ℤ) = legendreSym p 31 + 1 :=
    legendreSym.card_sqrts p hp 31
  rw [profile_integral h, show (quadraticRoots p : ℝ) - 1 = legendreSym p 31 by
    rw [sub_eq_iff_eq_add]; exact_mod_cast he]

theorem character_formula {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 31 = (if p % 4 = 1 then 1 else -1) * legendreSym 31 p := by
  have hm := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp
  split
  next h =>
    have e := legendreSym.quadratic_reciprocity_one_mod_four (q := 31) h (by decide)
    simpa using e.symm
  next h =>
    have e := legendreSym.quadratic_reciprocity_three_mod_four (p := 31) (q := p)
      (by decide) (by omega)
    simpa using e

theorem thirty_one_profile :
    goodIntegral 31 (1 / 7) explicitData.cycle (rootCounts 0) =
      good (-1) (localX 31) := by
  rw [profile_integral (by norm_num)]
  norm_num

end BeyondBox.SymmetricCover
