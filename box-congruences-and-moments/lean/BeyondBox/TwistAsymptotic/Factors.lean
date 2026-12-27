module

public import BeyondBox.TwistAsymptotic.Orbit
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Cubic factors and the rational branch count
-/

@[expose] public section

noncomputable section

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The cubic branch polynomial over the rational numbers. -/
def branchPoly (A B : ℤ) : ℚ[X] :=
  X ^ 3 + C (A : ℚ) * X + C (B : ℚ)

theorem branch_degree (A B : ℤ) : (branchPoly A B).natDegree = 3 := by
  have hl : (C (A : ℚ) * X + C (B : ℚ)).natDegree < (X ^ 3 : ℚ[X]).natDegree := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
    · simp
  rw [branchPoly, add_assoc, natDegree_add_eq_left_of_natDegree_lt hl, natDegree_X_pow]

theorem branch_ne_zero (A B : ℤ) : branchPoly A B ≠ 0 := by
  intro h
  have he := branch_degree A B
  rw [h, natDegree_zero] at he
  contradiction

def factors (A B : ℤ) : Finset ℚ[X] := (normalizedFactors (branchPoly A B)).toFinset

def finiteBranches (A B : ℤ) : Finset ℚ := (branchPoly A B).roots.toFinset

theorem branches_exact (A B : ℤ) : RootSet A B (finiteBranches A B) := by
  intro r
  rw [finiteBranches, Multiset.mem_toFinset, mem_roots (branch_ne_zero A B)]
  simp [IsRoot, branchPoly, cubic]

theorem factors_pos (A B : ℤ) : 0 < (factors A B).card := by
  have hu : ¬IsUnit (branchPoly A B) := by
    intro h
    have he := natDegree_eq_zero_of_isUnit h
    rw [branch_degree] at he
    contradiction
  obtain ⟨p, hp⟩ := exists_mem_normalizedFactors (branch_ne_zero A B) hu
  exact card_pos.mpr ⟨p, Multiset.mem_toFinset.mpr hp⟩

theorem linear_factors (A B : ℤ) :
    (factors A B).filter (fun p => p.natDegree = 1) =
      (finiteBranches A B).image (fun r => X - C r) := by
  ext p
  rw [mem_filter, factors, Multiset.mem_toFinset,
    Polynomial.mem_normalizedFactors_iff (branch_ne_zero A B)]
  constructor
  · rintro ⟨⟨_, hm, hd⟩, hn⟩
    have h : X - C (-p.coeff 0) = p := by
      rw [map_neg, sub_neg_eq_add]
      exact (hm.eq_X_add_C hn).symm
    refine mem_image.mpr ⟨-p.coeff 0, ?_, h⟩
    rw [finiteBranches, Multiset.mem_toFinset, mem_roots (branch_ne_zero A B),
      ← dvd_iff_isRoot, h]
    exact hd
  · intro h
    obtain ⟨r, hr, rfl⟩ := mem_image.mp h
    rw [finiteBranches, Multiset.mem_toFinset, mem_roots (branch_ne_zero A B)] at hr
    exact ⟨⟨irreducible_X_sub_C r, monic_X_sub_C r, dvd_iff_isRoot.mpr hr⟩,
      natDegree_X_sub_C r⟩

theorem linear_factors_card (A B : ℤ) :
    ((factors A B).filter (fun p => p.natDegree = 1)).card = (finiteBranches A B).card := by
  rw [linear_factors]
  apply card_image_of_injective
  intro r s h
  simpa using congrArg (Polynomial.eval 0) h

/-- The denominator adds one linear factor, namely the point at infinity. -/
def branchCount (A B : ℤ) : ℕ := (finiteBranches A B).card + 1
def factorCount (A B : ℤ) : ℕ := (factors A B).card

theorem branchCount_le (A B : ℤ) : branchCount A B ≤ factorCount A B + 1 := by
  rw [branchCount, ← linear_factors_card]
  exact Nat.add_le_add_right (card_filter_le _ _) _

end BeyondBox.TwistAsymptotic
