module

public import BeyondBox.SiftTuples.Powers
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Prescribing the Liouville sign on multiples in an interval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- Real-valued Liouville sign using the arithmetic function in Mathlib. -/
def Lio (n : ℕ) : ℝ := ArithmeticFunction.liouville n

def bit (σ : Bool) : ℝ := if σ then -1 else 1

theorem lio_mul (m n : ℕ) : Lio (m * n) = Lio m * Lio n := by
  simp only [Lio, ArithmeticFunction.liouville_apply_mul, Int.cast_mul]

theorem lio_abs {n : ℕ} (hn : n ≠ 0) : |Lio n| = 1 := by
  simp [Lio, ArithmeticFunction.liouville_apply hn, abs_pow]

theorem bit_abs (σ : Bool) : |bit σ| = 1 := by cases σ <;> simp [bit]

theorem sign_indicator (σ : Bool) {n : ℕ} (hn : n ≠ 0) :
    (if Lio n = bit σ then (1:ℝ) else 0) = (1 + bit σ * Lio n) / 2 := by
  have h := lio_abs hn
  rcases le_total 0 (Lio n) with hx | hx
  · rw [abs_of_nonneg hx] at h
    cases σ <;> norm_num [bit, h]
  · rw [abs_of_nonpos hx] at h
    have h' : Lio n = -1 := by linarith
    cases σ <;> norm_num [bit, h']

/-- Uniform summatory estimate at the quotient endpoints actually used.
Theorem 2.1 at exponent zero of Humphries (2013) gives a decaying `δ`. -/
def LiouvilleInput (t : ℕ) (δ : ℝ) : Prop :=
  ∀ y : ℕ, t ≤ y → |∑ k ∈ Ioc 0 y, Lio k| ≤ δ * y

theorem signed_multiples_sum (b : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ n ∈ (Ioc 0 b).filter (fun n => m ∣ n), Lio n) =
    Lio m * ∑ k ∈ Ioc 0 (b / m), Lio k := by
  rw [mul_sum]
  symm
  refine sum_bij (fun k _ => m * k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk₀, hk₁⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hm hk₀,
      (Nat.mul_comm m k).trans_le ((Nat.le_div_iff_mul_le hm).mp hk₁)⟩, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  · intro n hn
    obtain ⟨hg, ⟨k, rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨h₀, h₁⟩ := mem_Ioc.mp hg
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at h₀)
    exact ⟨k, mem_Ioc.mpr ⟨hk, (Nat.le_div_iff_mul_le hm).mpr
      ((Nat.mul_comm k m).trans_le h₁)⟩, rfl⟩
  · exact fun _ _ => (lio_mul _ _).symm

theorem sign_count_prefix (b : ℕ) {m : ℕ} (hm : 0 < m) (σ : Bool) :
    (((Ioc 0 b).filter fun n => Lio n = bit σ ∧ m ∣ n).card : ℝ) =
      (((b / m : ℕ) : ℝ) + bit σ * (Lio m * ∑ k ∈ Ioc 0 (b / m), Lio k)) / 2 := by
  rw [← signed_multiples_sum b hm, ← Nat.Ioc_filter_dvd_card_eq_div b m]
  let A := (Ioc 0 b).filter fun n => m ∣ n
  have h : ((Ioc 0 b).filter fun n => Lio n = bit σ ∧ m ∣ n) =
      A.filter (fun n => Lio n = bit σ) := by
    ext n
    simp only [A, mem_filter, and_assoc, and_comm, and_left_comm]
  rw [h, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  calc
    _ = ∑ n ∈ A, (1 + bit σ * Lio n) / 2 := by
      exact sum_congr rfl fun n hn => sign_indicator σ
        (mem_Ioc.mp (mem_filter.mp hn).1).1.ne'
    _ = _ := by
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, A]

theorem sign_prefix_error {t m b : ℕ} {δ : ℝ} (hm : 0 < m) (ht : t ≤ b / m)
    (hδ : 0 ≤ δ) (hl : LiouvilleInput t δ) (σ : Bool) :
    |(((Ioc 0 b).filter fun n => Lio n = bit σ ∧ m ∣ n).card : ℝ) -
      ((b : ℝ) / m) / 2| ≤ (1 + δ * (b / (m : ℝ))) / 2 := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo : ((b / m : ℕ) : ℝ) ≤ b / (m : ℝ) := by
    rw [le_div_iff₀ hmr]
    exact_mod_cast Nat.div_mul_le_self b m
  have hhi : (b : ℝ) / m < ((b / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hmr, add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hm
  have hx : |bit σ * (Lio m * ∑ k ∈ Ioc 0 (b / m), Lio k)| ≤ δ * (b / (m : ℝ)) := by
    rw [abs_mul, bit_abs, one_mul, abs_mul, lio_abs hm.ne', one_mul]
    exact (hl _ ht).trans (mul_le_mul_of_nonneg_left hlo hδ)
  rw [sign_count_prefix b hm σ, abs_le]
  rw [abs_le] at hx
  constructor <;> linarith

theorem sign_interval_error {t m a b : ℕ} {δ : ℝ} (hab : a ≤ b)
    (hm : 0 < m) (ht : t ≤ a / m) (hδ : 0 ≤ δ) (hl : LiouvilleInput t δ) (σ : Bool) :
    |(((Ioc a b).filter fun n => Lio n = bit σ ∧ m ∣ n).card : ℝ) -
      (b - (a : ℝ)) / m / 2| ≤ 1 + δ * (b / (m : ℝ)) := by
  have ha := sign_prefix_error hm ht hδ hl σ
  have hb := sign_prefix_error hm (ht.trans (Nat.div_le_div_right hab)) hδ hl σ
  have he : (((Ioc 0 b).filter fun n => Lio n = bit σ ∧ m ∣ n).card : ℝ) =
      (((Ioc 0 a).filter fun n => Lio n = bit σ ∧ m ∣ n).card : ℝ) +
      (((Ioc a b).filter fun n => Lio n = bit σ ∧ m ∣ n).card : ℝ) := by
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab,
      filter_union, card_union_of_disjoint, Nat.cast_add]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (disjoint_left.mpr fun _ hx hy => (not_lt.mpr (mem_Ioc.mp hx).2) (mem_Ioc.mp hy).1)
  rw [abs_le] at ha
  rw [he, abs_le] at hb
  rw [sub_div, abs_le]
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by exact_mod_cast hab : (a : ℝ) ≤ b) (by positivity : (0:ℝ) ≤ m)) hδ
  constructor <;> linarith

end BeyondBox.SiftTuples
