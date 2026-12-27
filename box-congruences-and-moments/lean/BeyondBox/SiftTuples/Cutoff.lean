module

public import BeyondBox.SiftTuples.Tail
public import BeyondBox.SiftTuples.Joint

/-!
# Cutoffs and literal Euler products for the integer model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

def initial (w : ℕ) := (range (w+1)).filter Nat.Prime

def cutoff {U : Finset ℕ} (w : ℕ) (p : U) := p.val ≤ w

def mertensProduct (w : ℕ) := ∏ p ∈ initial w, goodWeight p

variable {U : Finset ℕ} {w C : ℕ} {ι : Type*}

theorem cutoff_product (hP : ∀ p ∈ U, Nat.Prime p) (hU : initial w ⊆ U) (f : ℕ → ℝ) :
    (∏ p : U, if cutoff w p then f p.val else 1) = ∏ p ∈ initial w, f p := by
  have he : U.filter (· ≤ w) = initial w := by
    ext p
    constructor
    · intro h
      obtain ⟨hp, hw⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hw),hP p hp⟩
    · intro h
      exact mem_filter.mpr ⟨hU h, Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)⟩
  trans ∏ p ∈ U.attach, if p.val ≤ w then f p.val else 1
  · refine prod_congr rfl fun p _ => ?_
    by_cases hw : p.val ≤ w <;> simp [cutoff,hw]
  rw [prod_attach U (fun p => if p ≤ w then f p else 1), ← prod_filter, he]

theorem prefix_filter {f : ℕ → ℝ} (hf : ∀ p, ¬Nat.Prime p → f p = 1) :
    (∏ p ∈ initial w, f p) = ∏ p ∈ range (w+1), f p := by
  exact prod_subset (filter_subset _ _) fun p h hp =>
    hf p (fun hpr => hp (mem_filter.mpr ⟨h,hpr⟩))

theorem mertensProduct_pos (w : ℕ) : 0 < mertensProduct w :=
  prod_pos fun _ h => goodWeight_pos (mem_filter.mp h).2

theorem partialWeight_bound (hp : ∀ p ∈ U, Nat.Prime p) (hU : initial w ⊆ U)
    (k : U → Kind) (y : Evidence ι U C) :
    |partialWeight k (cutoff w) y| ≤ mertensProduct w := by
  have hx : ∀ p : U, 0 ≤ if cutoff w p then localWeight (k p) p.val (y.1 p) else 1 := by
    intro p
    split
    · exact localWeight_nonneg (hp p p.property) _ _
    · exact zero_le_one
  unfold partialWeight
  rw [abs_of_nonneg (prod_nonneg (s := univ) (fun p _ => hx p)), mertensProduct,
    ← cutoff_product hp hU]
  refine prod_le_prod₀ (fun p _ => hx p) fun p _ => ?_
  split
  · exact localWeight_le (hp p p.property) _ _
  · exact le_rfl

theorem partialSeries_bound (hp : ∀ p ∈ U, Nat.Prime p) (hU : initial w ⊆ U)
    (k : U → Kind) (n : ℕ) :
    partialSeries k (cutoff w) n ≤ mertensProduct w := by
  rw [mertensProduct, ← cutoff_product hp hU]
  refine prod_le_prod₀ ?_ ?_
  · intro p _
    split
    · exact (seriesFactor_pos (hp p p.property) _ _).le
    · exact zero_le_one
  · intro p _
    split
    · exact series_le (hp p p.property) _ _
    · exact le_rfl

def localKinds (U : Finset ℕ) (q : ℕ) (s : ℤ) (p : U) := kind q s p.val

theorem partialSeries_prefix (hp : ∀ p ∈ U, Nat.Prime p) (hU : initial w ⊆ U)
    (q : ℕ) (s : ℤ) (n : ℕ) :
    partialSeries (localKinds U q s) (cutoff w) n =
      ∏ p ∈ range (w+1), singularFactor q s n p := by
  rw [← prefix_filter (f := singularFactor q s n) (fun p h => by simp [singularFactor,h]),
    ← cutoff_product hp hU]
  exact prod_congr rfl fun p _ => by simp [singularFactor, hp p p.property, localKinds]

theorem series_error (hp : ∀ p ∈ U, Nat.Prime p) (hU : initial w ⊆ U)
    {q r : ℕ} {s : ℤ} (hq : q.Coprime s.natAbs) (hw : 0 < w)
    (hs : s ≠ 0) (hsw : s.natAbs ≤ w) (hq₀ : 0 < q) (hr : q < 2 ^ r)
    (n : ℕ) (he : eulerError w r (2*n) ≤ 1/2) :
    |partialSeries (localKinds U q s) (cutoff w) n - singularSeries q s n| ≤
      2 * eulerError w r (2*n) * mertensProduct w := by
  have ht := (series_tail hw hs hsw hq₀ hr n).error he
  rw [← partialSeries_prefix hp hU, abs_of_pos (partialSeries_pos hp _ _ _)] at ht
  rw [abs_sub_comm, singularSeries, ite_eq_left hq]
  exact ht.trans (mul_le_mul_of_nonneg_left (partialSeries_bound hp hU _ _)
    (by unfold eulerError; positivity))

end BeyondBox.SiftTuples
