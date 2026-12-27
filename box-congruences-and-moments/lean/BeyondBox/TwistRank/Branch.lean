module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.Ring

/-!
# The branch permutation restriction in characteristic two
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.TwistRank

variable {K ι : Type*} [Field K]

/-- Every root of a cycle polynomial has the multiplicity at one.
This comparison also works when the cycle length is even. -/
theorem cycle_bound (ω : K) (hw : ω ≠ 0) (k : ℕ) :
    rootMultiplicity ω (X ^ k - 1) ≤ rootMultiplicity (1 : K) (X ^ k - 1) := by
  by_cases h : IsRoot (X ^ k - 1) ω
  · have ht : ω ^ k = 1 := by simpa [IsRoot,sub_eq_zero] using h
    have he := rootMultiplicity_comp_C_mul_X_add_C (X ^ k - 1) ω 0 1 (isUnit_iff_ne_zero.mpr hw)
    have hp : (X ^ k - 1 : K[X]).comp (C ω * X + C 0) = X ^ k - 1 := by
      rw [map_zero, add_zero, sub_comp, one_comp, pow_comp, X_comp,
        mul_pow, ← map_pow, ht, map_one, one_mul]
    rw [hp, mul_one, add_zero] at he
    exact he.ge
  · rw [rootMultiplicity_eq_zero h]
    exact Nat.zero_le _

theorem permutation_bound (ω : K) (hw : ω ≠ 0) (s : Finset ι) (k : ι → ℕ) :
    rootMultiplicity ω (∏ i ∈ s, (X ^ k i - 1)) ≤
      rootMultiplicity (1 : K) (∏ i ∈ s, (X ^ k i - 1)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    rw [← map_one (C : K →+* K[X]), rootMultiplicity_C, rootMultiplicity_C]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    by_cases h : (X ^ k i - 1 : K[X]) * ∏ j ∈ s, (X ^ k j - 1) = 0
    · rw [h, rootMultiplicity_zero, rootMultiplicity_zero]
    rw [rootMultiplicity_mul h, rootMultiplicity_mul h]
    exact Nat.add_le_add (cycle_bound ω hw _) ih

/-- The characteristic polynomial in this lemma can be read after scalar
extension to an algebraic closure. No splitting of the isogeny modulo
two is assumed. -/
theorem branch_bound [IsAlgClosed K] [CharP K 2] (s : Finset ι) (k : ι → ℕ) (r : ℕ)
    (hk : ∀ i ∈ s, 0 < k i)
    (h : ((X : K[X]) ^ 2 + X + 1) ^ r ∣ ∏ i ∈ s, (X ^ k i - 1)) :
    3 * r ≤ ∑ i ∈ s, k i := by
  let p : K[X] := X ^ 2 + X + 1
  let q : K[X] := ∏ i ∈ s, (X ^ k i - 1)
  have hdeg : p.natDegree = 2 := by
    simpa [p] using (natDegree_quadratic (b := (1 : K)) (c := 1) (one_ne_zero : (1 : K) ≠ 0))
  have hn : p.degree ≠ 0 := by
    intro h0
    have h' : p.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    rw [hdeg] at h'
    contradiction
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root p hn
  have hw : ω ≠ 0 := by
    rintro rfl
    simp [IsRoot,p] at hω
  have hq : q ≠ 0 := by
    refine prod_ne_zero_iff.mpr ?_
    intro i hi
    simpa using X_pow_sub_C_ne_zero (hk i hi) (1 : K)
  have hmul : r ≤ rootMultiplicity ω q :=
    (le_rootMultiplicity_iff hq).mpr ((pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hω) r).trans h)
  have h1 : (X - 1 : K[X]) ^ r ∣ q := by
    have hm := hmul.trans (permutation_bound ω hw s k)
    simpa using (le_rootMultiplicity_iff hq).mp hm
  have hc : IsCoprime (X - 1) p := by
    have htwo : (2 : K[X]) = 0 := by
      simpa using (CharP.cast_eq_zero (K[X]) 2)
    refine ⟨-X - 2, 1, ?_⟩
    unfold p
    calc
      _ = (2 : K[X]) + 1 := by ring
      _ = 1 := by rw [htwo, zero_add]
  have hd : ((X : K[X]) ^ 3 - 1) ^ r ∣ q := by
    rw [show (X : K[X]) ^ 3 - 1 = (X - 1) * p by unfold p; ring, mul_pow]
    exact hc.pow.mul_dvd h1 h
  have hdeg' : ((X : K[X]) ^ 3 - 1).natDegree = 3 := by
    simpa using (natDegree_X_pow_sub_C (n := 3) (1 : K))
  have hb := natDegree_le_of_dvd hd hq
  rw [natDegree_pow, hdeg', Nat.mul_comm] at hb
  refine hb.trans (le_trans (by apply natDegree_prod_le) ?_)
  apply sum_le_sum
  intro i _
  exact le_of_eq (by simpa using (natDegree_X_pow_sub_C (n := k i) (1 : K)))

end BeyondBox.TwistRank
