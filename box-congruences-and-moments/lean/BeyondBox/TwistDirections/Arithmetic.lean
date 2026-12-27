module
public import BeyondBox.TwistDirections.Sieve

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Möbius inversion of the constrained projective density
-/

@[expose] public section

noncomputable section

open Finset Filter ArithmeticFunction
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology

/-- The ratio assigned to a new prime is the ratio of consecutive local densities.
Zero base masses are allowed. Only squarefree lifts matter. -/
structure Density (ρ : ℕ → ℝ) (a : ℝ) where
  base : ℝ
  ratio : ℕ → ℝ
  nonprime : ∀ p, ¬p.Prime → ratio p = 0
  summable_ratio : Summable ratio
  lift : ∀ k, Squarefree k → ρ k = base * prodPrimeFactors ratio k
  exact_mass : a = base * ∏' p, (1-ratio p)
  nonneg : ∀ k, 0 ≤ ρ k
  summable : Summable ρ

private def cutoff (s : Finset ℕ) := ∏ i ∈ s.erase 0, i

private theorem cutoff_ne (s : Finset ℕ) : cutoff s ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h => (mem_erase.mp h).1

private theorem divides_cutoff {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (h : i ≠ 0) :
    i ∣ cutoff s := dvd_prod_of_mem _ (mem_erase.mpr ⟨h,hi⟩)

private theorem tendsto_divisors :
    Tendsto (fun s => insert 0 (cutoff s).divisors) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro s i hi
  by_cases h : i = 0
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert.mpr (Or.inr (Nat.mem_divisors.mpr ⟨divides_cutoff hi h, cutoff_ne _⟩))

variable {ρ : ℕ → ℝ} {a : ℝ}

theorem Density.summable_mob (D : Density ρ a) : Summable (fun k => mob k * ρ k) := by
  apply Summable.of_norm_bounded D.summable
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.nonneg _)]
  exact mul_le_of_le_one_left (D.nonneg _) (abs_mob_le k)

private theorem Density.finite (D : Density ρ a) (s : Finset ℕ) :
    (∑ k ∈ insert 0 (cutoff s).divisors, mob k * ρ k) =
      D.base * ∏ p ∈ (cutoff s).primeFactors ∪ s, (1 - D.ratio p) := by
  have hp : ∏ p ∈ (cutoff s).primeFactors, (1 - prodPrimeFactors D.ratio p) =
      ∏ p ∈ (cutoff s).primeFactors ∪ s, (1 - D.ratio p) := by
    trans ∏ p ∈ (cutoff s).primeFactors, (1 - D.ratio p)
    · apply prod_congr rfl
      intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      rw [prodPrimeFactors_apply h.ne_zero, Nat.Prime.primeFactors h, prod_singleton]
    · apply prod_subset (subset_union_left)
      intro p hp hs
      have hnp : ¬ p.Prime := fun h => hs (Nat.mem_primeFactors.mpr
        ⟨h, divides_cutoff ((mem_union.mp hp).resolve_left hs) h.ne_zero, cutoff_ne _⟩)
      rw [D.nonprime _ hnp, sub_zero]
  rw [← hp, IsMultiplicative.prodPrimeFactors_one_sub _ (IsMultiplicative.prodPrimeFactors D.ratio)
    (cutoff_ne _), mul_sum, sum_insert (by simp), show mob 0 = 0 by simp [mob], zero_mul, zero_add]
  apply sum_congr rfl
  intro k _
  by_cases hk : Squarefree k
  · rw [D.lift _ hk]
    unfold mob
    ring
  · simp [mob, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]

/-- Passing to the limit in finite inclusion-exclusion. The index sets for the
divisor sums and the prime products both eventually contain every prescribed finite set. -/
theorem Density.inversion (D : Density ρ a) :
    HasSum (fun k => mob k * ρ k) a := by
  have hp : Multipliable (fun p => 1 - D.ratio p) :=
    multipliable_one_sub_of_summable D.summable_ratio.norm
  have ht : Tendsto (fun s => (cutoff s).primeFactors ∪ s) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => subset_union_right) tendsto_id
  have hs := D.summable_mob.hasSum.comp tendsto_divisors
  have hh := (hp.hasProd.comp ht).const_mul D.base
  have he : (∑' k, mob k * ρ k) = a := by
    rw [D.exact_mass]
    exact tendsto_nhds_unique hs (hh.congr' (Eventually.of_forall fun s => (D.finite s).symm))
  rw [← he]
  exact D.summable_mob.hasSum

def densityTail (ρ : ℕ → ℝ) (K : ℕ) := ∑' k, if K < k then ρ k else 0

theorem Density.partial (D : Density ρ a) (K : ℕ) :
    |(∑ k ∈ Icc 1 K, mob k * ρ k) - a| ≤ densityTail ρ K := by
  let f := fun k => if k ∈ Icc 1 K then mob k * ρ k else 0
  have hF : HasSum f (∑ k ∈ Icc 1 K, mob k * ρ k) := by
    have he : ∑ k ∈ Icc 1 K, f k = ∑ k ∈ Icc 1 K, mob k * ρ k :=
      sum_congr rfl fun k hk => ite_eq_left hk
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
  let g := fun k => if K < k then ρ k else 0
  have hg : Summable g := by
    exact Summable.of_nonneg_of_le (fun k => by unfold g; split <;> simp [D.nonneg])
      (fun k => by unfold g; split <;> simp [D.nonneg]) D.summable
  have he (k : ℕ) : |f k - mob k * ρ k| ≤ g k := by
    by_cases hk : k = 0
    · simp [hk,f,g,mob]
    by_cases h : K < k
    · simp only [f, g, ite_eq_left h, ite_eq_right (show k ∉ Icc 1 K from
        fun h' => h.not_ge (mem_Icc.mp h').2), zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (D.nonneg k)]
      exact mul_le_of_le_one_left (D.nonneg _) (abs_mob_le _)
    · simp [f,g,h, (show 1 ≤ k from Nat.pos_of_ne_zero hk), le_of_not_gt h]
  have h := hF.sub D.inversion
  rw [abs_le]
  exact ⟨hasSum_le (fun k => (abs_le.mp (he k)).1) hg.hasSum.neg h,
    hasSum_le (fun k => (abs_le.mp (he k)).2) h hg.hasSum⟩

end BeyondBox.TwistDirections

/-!
# Counting in the projective root lattices
-/

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

/-- Primitive mass per projective root, including the factor m arising from
the square of the real dilation. Here z is the unrestricted primitive density. -/
def rootCore (z : ℝ) (m k : ℕ) : ℝ :=
  (m:ℝ) * z / ((m:ℝ)*k)^2 * ∏ p ∈ (m*k).primeFactors, (1+1/(p:ℝ))⁻¹

variable {V W : Type*} {m K : ℕ} {x v z a : ℝ}

/-- The root assigned to a primitive vector, after the prescribed profile has been fixed. -/
structure Roots (R : Row V m) (W : Type*) where
  roots : ℕ → Finset W
  tag : ℕ → V → W
  valid : ∀ k, 0 < k → ∀ y ∈ R.vectors, (m*k)^2 ∣ R.q y → tag k y ∈ roots k

variable {R : Row V m}

def Roots.count (T : Roots R W) (k : ℕ) (j : W) : ℝ :=
  ((R.vectors.filter fun y => (m*k)^2 ∣ R.q y).filter fun y => T.tag k y = j).card

theorem Roots.partition (T : Roots R W) {k : ℕ} (hk : 0 < k) :
    R.latticeCount k = ∑ j ∈ T.roots k, T.count k j := by
  unfold Row.latticeCount count
  rw [← Nat.cast_sum]
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply card_eq_sum_card_fiberwise
  intro y hy
  exact T.valid k hk y (mem_filter.mp hy).1 (mem_filter.mp hy).2

def Roots.mass (T : Roots R W) (z : ℝ) (k : ℕ) :=
  ((T.roots k).card : ℝ) * rootCore z m k

/-- Quantitative input for a single primitive lattice. The parameter x is sqrt X
and the function err collects the geometric discrepancy for each individual root. -/
structure RootEstimate (T : Roots R W) (x v z a : ℝ) (K : ℕ) where
  large : K ≤ R.bound
  law : Density (T.mass z) a
  err : ℕ → W → ℝ
  root : ∀ k ∈ Icc 1 K, ∀ j ∈ T.roots k,
    |T.count k j - x * v * rootCore z m k| ≤ err k j

variable {T : Roots R W}

def RootEstimate.latticeError (H : RootEstimate T x v z a K) :=
  ∑ k ∈ Icc 1 K, ∑ j ∈ T.roots k, H.err k j

theorem RootEstimate.discrepancy (H : RootEstimate T x v z a K) :
    |(∑ k ∈ Icc 1 K, mob k * R.latticeCount k) -
      x*v*(∑ k ∈ Icc 1 K, mob k * T.mass z k)| ≤ H.latticeError := by
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro k hk
  have he : mob k * R.latticeCount k - x*v*(mob k * T.mass z k) =
      mob k * ∑ j ∈ T.roots k, (T.count k j - x*v*rootCore z m k) := by
    rw [T.partition (mem_Icc.mp hk).1, sum_sub_distrib, sum_const, nsmul_eq_mul, Roots.mass]
    ring
  rw [he, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mob_le k)).trans
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum (H.root k hk)))

/-- Exact square-part sieve. The three errors are the discarded actual points,
the discrepancy of retained lattices, and the discarded main densities. -/
theorem RootEstimate.sieve (H : RootEstimate T x v z a K)
    (hx : 0 ≤ x) (hv : 0 ≤ v) :
    |R.exactCount - x*v*a| ≤ R.tail K + H.latticeError +
      x*v*densityTail (T.mass z) K := by
  let h := ∑ k ∈ Icc 1 K, mob k * R.latticeCount k
  let b := ∑ k ∈ Icc 1 K, mob k * T.mass z k
  have he : R.exactCount - x*v*a =
      (R.exactCount - h) + (h - x*v*b) + x*v*(b-a) := by ring
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (R.truncation H.large) H.discrepancy)) ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg hx hv)]
  exact mul_le_mul_of_nonneg_left (H.law.partial K) (mul_nonneg hx hv)

end BeyondBox.TwistDirections
