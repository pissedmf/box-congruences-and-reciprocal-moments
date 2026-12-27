module

public import Mathlib.Algebra.Field.ZMod

/-!
# Arithmetic of prime-square lifts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

variable {p : ℕ}

/-- Reduction from the square modulus. -/
def reduce (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

theorem reduce_apply (x : ZMod (p ^ 2)) : reduce p x = ZMod.cast x := rfl

variable [Fact p.Prime]

theorem reduce_val (x : ZMod p) : reduce p (x.val : ZMod (p ^ 2)) = x := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem reduce_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (reduce p) :=
  fun x => ⟨x.val, reduce_val x⟩

theorem p_mul_zero_iff (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = 0 ↔ reduce p x = 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff]
  generalize x.val = k
  rw [sq p, Nat.mul_dvd_mul_iff_left hp]

theorem p_mul_eq_iff (x y : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = (p : ZMod (p ^ 2)) * y ↔ reduce p x = reduce p y := by
  rw [← sub_eq_zero, ← mul_sub, p_mul_zero_iff, map_sub, sub_eq_zero]

theorem p_mul_val (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * (reduce p x).val = (p : ZMod (p ^ 2)) * x :=
  (p_mul_eq_iff (p := p) _ _).mpr (reduce_val _)

/-- Additive identification of the residue field with the square-zero ideal. -/
def step (p : ℕ) [Fact p.Prime] : ZMod p →+ ZMod (p ^ 2) where
  toFun x := (p : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2))
  map_zero' := by simp
  map_add' x y := by
    rw [← mul_add]
    exact (p_mul_eq_iff (p := p) _ _).mpr (by rw [reduce_val, map_add, reduce_val, reduce_val])

theorem step_apply (x : ZMod p) : step p x = (p : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2)) := rfl

@[simp] theorem step_reduce (x : ZMod (p ^ 2)) : step p (reduce p x) = (p : ZMod (p ^ 2)) * x := p_mul_val x

@[simp] theorem reduce_step (x : ZMod p) : reduce p (step p x) = 0 := by
  rw [step_apply, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem step_injective (p : ℕ) [Fact p.Prime] : Function.Injective (step p) := by
  intro x y h
  rw [step_apply, step_apply, p_mul_eq_iff, reduce_val, reduce_val] at h
  exact h

theorem step_mul (x : ZMod p) (y : ZMod (p ^ 2)) :
    step p x * y = step p (x * reduce p y) := by
  obtain ⟨z, rfl⟩ := reduce_surjective p x
  rw [← map_mul, step_reduce, step_reduce, mul_assoc]

@[simp] theorem step_sq (x : ZMod p) : step p x ^ 2 = 0 := by
  rw [sq (step p x), step_mul, reduce_step, mul_zero, map_zero]

theorem exists_step {x : ZMod (p ^ 2)} (hx : reduce p x = 0) : ∃ t, step p t = x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨k, hk⟩ := hx
  use reduce p (k : ZMod (p ^ 2))
  rw [step_reduce, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]

theorem exists_add_step {x y : ZMod (p ^ 2)} (h : reduce p x = reduce p y) :
    ∃ t, y + step p t = x := by
  obtain ⟨t, ht⟩ := exists_step (x := x - y) (by rw [map_sub, h, sub_self])
  exact ⟨t, by rw [ht, add_comm, sub_add_cancel]⟩

/-- A first-order expansion with invertible slope gives exactly one lift. -/
theorem unique_lift {F : ZMod (p ^ 2) → ZMod (p ^ 2)} {a : ZMod p} (v : ZMod (p ^ 2))
    (hv : reduce p (F v) = 0) (ha : a ≠ 0)
    (ht : ∀ w : ZMod p, F (v + step p w) = F v + step p (w * a)) :
    ∃! x, reduce p x = reduce p v ∧ F x = 0 := by
  obtain ⟨b, hb⟩ := exists_step hv
  have hiff (w : ZMod p) : F (v + step p w) = 0 ↔ w = -b / a := by
    rw [ht, ← hb, ← map_add, ← map_zero (step p), (step_injective p).eq_iff,
      eq_div_iff ha, add_comm b, ← eq_neg_iff_add_eq_zero]
  refine ⟨v + step p (-b / a), ⟨?_, (hiff _).mpr rfl⟩, ?_⟩
  · rw [map_add, reduce_step, add_zero]
  · rintro x ⟨hx, hx'⟩
    obtain ⟨t, rfl⟩ := exists_add_step hx
    rw [(hiff t).mp hx']

end BeyondBox.SquareAlgebra
