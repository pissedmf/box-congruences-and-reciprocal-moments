module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Real interval endpoints and outer-volume accounting
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

/-- Last integer below a positive endpoint, either strictly or weakly. -/
def cutIndex (strict : Bool) (t : ℝ) := if strict then ⌈t⌉₊ - 1 else ⌊t⌋₊

theorem cutIndex_spec (strict : Bool) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    n ≤ cutIndex strict t ↔ if strict then (n : ℝ) < t else n ≤ t := by
  cases strict with
  | false => exact Nat.le_floor_iff ht.le
  | true =>
    change n ≤ ⌈t⌉₊ - 1 ↔ (n : ℝ) < t
    have h := Nat.one_le_ceil_iff.mpr ht
    rw [← Nat.lt_ceil]
    omega

theorem cutIndex_bounds (strict : Bool) {t : ℝ} (ht : 0 < t) :
    (cutIndex strict t : ℝ) ≤ t ∧ t ≤ (cutIndex strict t : ℝ) + 1 := by
  cases strict with
  | false => exact ⟨Nat.floor_le ht.le, (Nat.lt_floor_add_one t).le⟩
  | true =>
    simp only [cutIndex, ite_true, Nat.cast_sub (Nat.one_le_ceil_iff.mpr ht), Nat.cast_one]
    constructor <;> linarith [Nat.le_ceil t, Nat.ceil_lt_add_one ht.le]

/-- A real subinterval with four possible endpoint conventions. Degenerate intervals
are permitted, including an isolated integer. -/
structure Segment where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  ordered : lo ≤ hi
  leftOpen : Bool
  rightOpen : Bool

namespace Segment

variable (J : Segment)

def carrier := {t | (if J.leftOpen then J.lo < t else J.lo ≤ t) ∧
  (if J.rightOpen then t < J.hi else t ≤ J.hi)}

def start := cutIndex (!J.leftOpen) J.lo

def stop := max J.start (cutIndex J.rightOpen J.hi)

def width := J.hi - J.lo

def count : ℝ := J.stop - (J.start : ℝ)

theorem start_le_stop : J.start ≤ J.stop := le_max_left _ _

theorem connected : Set.OrdConnected J.carrier := by
  refine Set.ordConnected_def.mpr fun x hx y hy z hz => ?_
  obtain ⟨hx, _⟩ := hx
  obtain ⟨_, hy⟩ := hy
  constructor
  · by_cases h : J.leftOpen
    · rw [ite_eq_left h] at hx ⊢
      exact hx.trans_le hz.1
    · rw [ite_eq_right h] at hx ⊢
      exact hx.trans hz.1
  · by_cases h : J.rightOpen
    · rw [ite_eq_left h] at hy ⊢
      exact hz.2.trans_lt hy
    · rw [ite_eq_right h] at hy ⊢
      exact hz.2.trans hy

theorem mem_iff (n : ℕ) : (n : ℝ) ∈ J.carrier ↔ J.start < n ∧ n ≤ J.stop := by
  have ht : J.start < n ↔ if J.leftOpen then J.lo < (n : ℝ) else J.lo ≤ n := by
    rw [← not_le, start, cutIndex_spec _ J.pos]
    cases J.leftOpen <;> simp
  have hu : J.start < n ∧ n ≤ J.stop ↔
      J.start < n ∧ n ≤ cutIndex J.rightOpen J.hi := by unfold stop; omega
  rw [hu, ht, cutIndex_spec _ (J.pos.trans_le J.ordered)]
  rfl

theorem count_nonneg : 0 ≤ J.count := sub_nonneg.mpr (by exact_mod_cast J.start_le_stop)

theorem width_nonneg : 0 ≤ J.width := sub_nonneg.mpr J.ordered

theorem count_width_gap : |J.count - J.width| ≤ 1 := by
  have ha := cutIndex_bounds (!J.leftOpen) J.pos
  have hb := cutIndex_bounds J.rightOpen (J.pos.trans_le J.ordered)
  unfold count stop start width
  rw [Nat.cast_max, abs_le]
  have h := J.ordered
  rcases le_total (cutIndex (!J.leftOpen) J.lo : ℝ)
      (cutIndex J.rightOpen J.hi : ℝ) with he | he
  · rw [max_eq_right he]
    constructor <;> linarith
  · rw [max_eq_left he]
    constructor <;> linarith

end Segment

variable {ι : Type*}

/-- A telescoping bound for perturbed products with no lower bound on individual lengths. -/
theorem product_error (A : Finset ι) {x y H : ι → ℝ} {z : ℝ}
    (hz : 0 ≤ z) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ H i)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ H i) (he : ∀ i, |x i - y i| ≤ z * H i) :
    |(∏ i ∈ A, x i) - ∏ i ∈ A, y i| ≤ A.card * z * ∏ i ∈ A, H i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hl : 0 ≤ ∏ j ∈ A, x j := prod_nonneg fun j _ => (hx j).1
    have hp : ∏ j ∈ A, x j ≤ ∏ j ∈ A, H j := prod_le_prod₀
      (fun j _ => (hx j).1) (fun j _ => (hx j).2)
    have hh := (hx i).1.trans (hx i).2
    rw [prod_insert hi, prod_insert hi, prod_insert hi, card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    refine (abs_sub_le _ (y i * ∏ j ∈ A, x j) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (hy i).1]
    refine (add_le_add (mul_le_mul (he i) hp hl (mul_nonneg hz hh))
      (mul_le_mul (hy i).2 ih (abs_nonneg _) hh)).trans_eq ?_
    ring

/-- The cost of replacing integer volumes by real volumes remains measured against
the outer box. One may take z to be the reciprocal shortest outer length. -/
theorem rounding_cost [Fintype ι] (J : ι → Segment) {H : ι → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hH : ∀ i, 1 ≤ H i) (hJ : ∀ i, (J i).width ≤ H i) (he : ∀ i, 1 ≤ z * H i) :
    |(∏ i, (J i).count) - ∏ i, (J i).width| ≤
      Fintype.card ι * z * (2 ^ Fintype.card ι * ∏ i, H i) := by
  have hx (i) : 0 ≤ (J i).count ∧ (J i).count ≤ 2 * H i := by
    exact ⟨(J i).count_nonneg, by linarith [(abs_le.mp (J i).count_width_gap).2, hH i, hJ i]⟩
  have hy (i) : 0 ≤ (J i).width ∧ (J i).width ≤ 2 * H i :=
    ⟨(J i).width_nonneg, by linarith [hJ i, hH i]⟩
  have ht (i) : |(J i).count - (J i).width| ≤ z * (2 * H i) :=
    (J i).count_width_gap.trans (by linarith [he i])
  simpa only [prod_mul_distrib, prod_const, card_univ] using product_error univ hz hx hy ht

end BeyondBox.LocalTitchmarsh
