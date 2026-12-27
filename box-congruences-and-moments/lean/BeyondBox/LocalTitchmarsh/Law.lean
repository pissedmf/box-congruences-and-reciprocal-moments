module

public import BeyondBox.SiftTuples.Factors
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countable local probability laws and finite products
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Filter BeyondBox.SiftTuples
open scoped Topology

theorem unit_mass_from_exhaustion {X Y : Type*} [SemilatticeSup X] [Nonempty X]
    (f : Y → ℝ) (A : X → Finset Y) (hf : ∀ y, 0 ≤ f y)
    (ha : Tendsto A atTop atTop)
    (hl : Tendsto (fun t => ∑ y ∈ A t, f y) atTop (𝓝 1)) : HasSum f 1 := by
  have hs : Summable f := by
    apply summable_of_sum_le hf (c := 1)
    intro B
    refine ge_of_tendsto hl ?_
    filter_upwards [ha.eventually (eventually_ge_atTop B)] with t ht
    exact sum_le_sum_of_subset_of_nonneg ht (fun y _ _ => hf y)
  have ht : Tendsto (fun B : Finset Y => ∑ y ∈ B, f y) atTop (𝓝 (∑' y, f y)) := hs.hasSum
  have he : ∑' y, f y = 1 := tendsto_nhds_unique (ht.comp ha) hl
  rw [← he]
  exact hs.hasSum

/-- Independent probability coordinates with possibly infinite individual alphabets. -/
theorem family_mass {ι Y : Type*} [Fintype ι] (f : ι → Y → ℝ)
    (hn : ∀ i y, 0 ≤ f i y) (h : ∀ i, HasSum (f i) 1) :
    HasSum (fun y : ι → Y => ∏ i, f i (y i)) 1 := by
  let A (B : Finset Y) := Fintype.piFinset fun _ : ι => B
  have ha : Tendsto A atTop atTop := by
    refine tendsto_atTop.mpr fun T => eventually_atTop.mpr ⟨T.biUnion fun y => univ.image y, ?_⟩
    intro B hB y hy
    exact Fintype.mem_piFinset.mpr fun i => hB (mem_biUnion.mpr
      ⟨y, hy, mem_image_of_mem y (mem_univ i)⟩)
  refine unit_mass_from_exhaustion _ A (fun y => prod_nonneg fun i _ => hn i _) ha ?_
  have hl := tendsto_finsetProd (f := fun i (B : Finset Y) => ∑ y ∈ B, f i y)
    (a := fun _ => (1 : ℝ)) (x := atTop) univ (fun i _ => h i)
  simpa only [A, sum_prod_piFinset, prod_const_one] using hl

theorem adjoin_finite_law {Y Z : Type*} [Fintype Z]
    (f : Y → ℝ) (g : Z → ℝ) (hf : ∀ y, 0 ≤ f y) (hg : ∀ z, 0 ≤ g z)
    (h : HasSum f 1) (hr : ∑ z, g z = 1) :
    HasSum (fun y : Y × Z => f y.1 * g y.2) 1 := by
  let A (B : Finset Y) := B ×ˢ (univ : Finset Z)
  have ha : Tendsto A atTop atTop := by
    refine tendsto_atTop.mpr fun T => eventually_atTop.mpr ⟨T.image Prod.fst, ?_⟩
    intro B hB y hy
    exact mem_product.mpr ⟨hB (mem_image_of_mem Prod.fst hy), mem_univ _⟩
  refine unit_mass_from_exhaustion _ A (fun y => mul_nonneg (hf _) (hg _)) ha ?_
  simp only [A, sum_product, ← mul_sum, hr, mul_one]
  exact h

variable {ι : Type*} [Fintype ι]

def geometricColumn (p : ℕ) (z : ι → ℕ) : ℝ :=
  ∏ i, (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (z i)

theorem geometricColumn_nonneg {p : ℕ} (hp : p.Prime) (z : ι → ℕ) :
    0 ≤ geometricColumn p z := by
  have ht := prime_rate hp
  exact prod_nonneg fun _ _ => mul_nonneg (sub_nonneg.mpr ht.2) (pow_nonneg ht.1 _)

theorem geometricColumn_mass {p : ℕ} (hp : p.Prime) :
    HasSum (geometricColumn (ι := ι) p) 1 := by
  have hl : 1 / (p : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ (prime_gt_one hp)
  have hr := (prime_rate hp).1
  have h := (hasSum_geometric_of_lt_one hr hl).mul_left (1 - 1 / (p : ℝ))
  rw [mul_inv_cancel₀ (sub_pos.mpr hl).ne'] at h
  exact family_mass (fun (_ : ι) e => (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ e)
    (fun _ _ => mul_nonneg (sub_nonneg.mpr hl.le) (pow_nonneg hr _)) (fun _ => h)

/-- An affine tilt of one distinguished atom. -/
theorem affine_tilt {Y : Type*} [Zero Y] (f : Y → ℝ) (a b : ℝ)
    (h : HasSum f 1) :
    HasSum (fun y => (if y = 0 then a else b) * f y) (a * f 0 + b * (1 - f 0)) := by
  have ht := (hasSum_ite_eq (0 : Y) ((a - b) * f 0)).add (h.mul_left b)
  rw [show (a - b) * f 0 + b * 1 = a * f 0 + b * (1 - f 0) by ring] at ht
  refine ht.congr_fun fun y => ?_
  by_cases hy : y = 0
  · simp [hy]
    ring
  · simp [hy]

end BeyondBox.LocalTitchmarsh

end

/-!
# The unbounded joint law of exponents and Liouville signs
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

/-- The first value is for the all-unit vector. -/
def zeroValue (k : Kind) (p : ℕ) : ℝ :=
  match k with
  | .regular => unitWeight p
  | _ => goodWeight p

def otherValue (k : Kind) (p : ℕ) : ℝ :=
  match k with
  | .shift => 0
  | _ => goodWeight p

variable {ι : Type*} {p C : ℕ}

theorem weight_binary (k : Kind) (p : ℕ) (y : ι → Fin (C+1)) :
    localWeight k p y = if y = 0 then zeroValue k p else otherValue k p := by
  cases k <;> simp [localWeight, zeroValue, otherValue]

theorem value_nonneg (k : Kind) (hp : p.Prime) :
    0 ≤ zeroValue k p ∧ 0 ≤ otherValue k p := by
  cases k with
  | shift => exact ⟨(goodWeight_pos hp).le, le_rfl⟩
  | modulus => exact ⟨(goodWeight_pos hp).le, (goodWeight_pos hp).le⟩
  | regular => exact ⟨unitWeight_nonneg hp, (goodWeight_pos hp).le⟩

variable [Fintype ι]

/-- The local law on the full exponent vector, with no cut on its entries. -/
def geometricTilt (k : Kind) (p : ℕ) (y : ι → ℕ) : ℝ :=
  (if y = 0 then zeroValue k p else otherValue k p) * geometricColumn p y /
    seriesFactor k p (Fintype.card ι)

theorem geometricTilt_nonneg (k : Kind) (hp : p.Prime) (y : ι → ℕ) :
    0 ≤ geometricTilt k p y := by
  apply div_nonneg _ (seriesFactor_pos hp k _).le
  apply mul_nonneg _ (geometricColumn_nonneg hp y)
  split
  · exact (value_nonneg k hp).1
  · exact (value_nonneg k hp).2

/-- The cap-one calculation of the local expectation suffices because the weight
depends only on whether every valuation is zero. -/
theorem geometricTilt_mass [Nonempty ι] (k : Kind) (hp : p.Prime) :
    HasSum (geometricTilt (ι := ι) k p) 1 := by
  have he := local_expectation (ι := ι) (C := 1) hp (by decide) k
  simp_rw [weight_binary] at he
  rw [binary_expectation _ _ _ (column_sum _ _), zero_column p (by decide : 0 < 1)] at he
  have hz : geometricColumn p (0 : ι → ℕ) = (1 - 1 / (p:ℝ)) ^ Fintype.card ι := by
    simp [geometricColumn]
  have hb := affine_tilt (geometricColumn (ι := ι) p) (zeroValue k p) (otherValue k p)
    (geometricColumn_mass hp)
  rw [hz, he] at hb
  have ht := hb.div_const (seriesFactor k p (Fintype.card ι))
  rw [div_self (seriesFactor_pos hp k _).ne'] at ht
  exact ht.congr_fun fun y => by by_cases hy : y = 0 <;> simp [geometricTilt, hy]

/-- A simultaneous atom for every prime of a finite observation set, all axes and all signs. -/
abbrev Valuations (ι : Type*) (U : Finset ℕ) := (U → ι → ℕ) × (ι → Bool)

variable {U : Finset ℕ}

def exponentLaw (k : U → Kind) (y : Valuations ι U) : ℝ :=
  (∏ p : U, geometricTilt (k p) p.val (y.1 p)) * fairSigns y.2

theorem exponentLaw_nonneg (hp : ∀ p ∈ U, Nat.Prime p) (k : U → Kind)
    (y : Valuations ι U) : 0 ≤ exponentLaw k y :=
  mul_nonneg (prod_nonneg fun p _ => geometricTilt_nonneg _ (hp _ p.prop) _)
    (prod_nonneg fun _ _ => by norm_num)

theorem exponentLaw_mass [Nonempty ι] (hp : ∀ p ∈ U, Nat.Prime p) (k : U → Kind) :
    HasSum (exponentLaw (ι := ι) k) 1 := by
  refine adjoin_finite_law (fun y : U → ι → ℕ => ∏ p : U, geometricTilt (k p) p.val (y p)) fairSigns
    (fun y => prod_nonneg fun p _ => geometricTilt_nonneg _ (hp _ p.prop) _)
    (fun _ => prod_nonneg fun _ _ => by norm_num) ?_ fairSigns_sum
  exact family_mass (fun p : U => geometricTilt (k p) p.val)
    (fun p => geometricTilt_nonneg _ (hp _ p.prop))
    (fun p => geometricTilt_mass _ (hp _ p.prop))

end BeyondBox.LocalTitchmarsh
