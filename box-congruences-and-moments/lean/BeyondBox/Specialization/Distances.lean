module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Prime divisors of polynomial values on an interval

For a fixed centre, the product of the nonzero distances to an
interval of length L divides (L!)². We only need the valuation bound.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {p : ℕ} [Fact p.Prime] {L : ℕ}

theorem interval (p L : ℕ) [Fact p.Prime] :
    ∑ x ∈ range L, multiplicity p (x+1) = multiplicity p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      Nat.multiplicity_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), add_comm]

def record (t x : ℕ) := (((x : ℤ)-t).natAbs - 1, decide (x < t))

theorem distances {S : Finset ℕ} (hS : S ⊆ range L) {t : ℕ} (ht : t ∈ S) (p : ℕ)
    [Fact p.Prime] :
    ∑ x ∈ S.erase t, padicValInt p ((x : ℤ)-t) ≤ 2 * multiplicity p L.factorial := by
  let f (z : ℕ × Bool) := multiplicity p (z.1+1)
  have hi : Set.InjOn (record t) (S.erase t) := by
    intro x hx y hy he
    have hx' := (mem_erase.mp hx).1
    have hy' := (mem_erase.mp hy).1
    simp [record] at he
    omega
  have hs : (S.erase t).image (record t) ⊆ range L ×ˢ (univ : Finset Bool) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hx' := mem_range.mp (hS (mem_erase.mp hx).2)
    have ht' := mem_range.mp (hS ht)
    exact mem_product.mpr ⟨mem_range.mpr (by unfold record; dsimp; omega), mem_univ _⟩
  calc
    _ = ∑ z ∈ (S.erase t).image (record t), f z := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro x hx
      have hh := (mem_erase.mp hx).1
      change multiplicity p ((x : ℤ)-t).natAbs = multiplicity p (((x : ℤ)-t).natAbs - 1 + 1)
      congr 1
      omega
    _ ≤ ∑ z ∈ range L ×ˢ (univ : Finset Bool), f z :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.zero_le _
    _ = _ := by simp [sum_product, f, ← mul_sum, interval]

theorem residual {a b : ℤ} {w : ℕ} (ha : a ≠ 0) (h : (p : ℤ)^w ∣ a*b) :
    (p : ℤ) ^ (w - padicValInt p a) ∣ b := by
  by_cases hb : b = 0
  · rw [hb]; exact dvd_zero _
  have hv := ((padicValInt_dvd_iff _ _).mp h).resolve_left (mul_ne_zero ha hb)
  rw [padicValInt.mul ha hb] at hv
  exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

end BeyondBox.Specialization
