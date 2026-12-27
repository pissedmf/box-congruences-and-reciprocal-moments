module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Integer rectangles and small translates in the plane
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


/-- The half-open rectangle used to sample lattice points. -/
def rect (a b U V : ℝ) : Finset (ℤ × ℤ) :=
  Ioc ⌊a⌋ ⌊a+U⌋ ×ˢ Ioc ⌊b⌋ ⌊b+V⌋

@[simp] theorem mem_rect {a b U V : ℝ} {p : ℤ × ℤ} :
    p ∈ rect a b U V ↔
    (a < (p.1:ℝ) ∧ (p.1:ℝ) ≤ a + U) ∧ (b < (p.2:ℝ) ∧ (p.2:ℝ) ≤ b + V) := by
  simp [rect, Int.floor_lt, Int.le_floor]

namespace Plane

variable {a b U V t u v : ℝ} {p q : ℤ × ℤ}

theorem side (a : ℝ) (hU : 0 ≤ U) :
    U - 1 ≤ ((Ioc ⌊a⌋ ⌊a+U⌋).card : ℝ) ∧ ((Ioc ⌊a⌋ ⌊a+U⌋).card : ℝ) ≤ U + 1 := by
  rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg
    (sub_nonneg.mpr (Int.floor_le_floor (le_add_of_nonneg_right hU))), Int.cast_sub]
  constructor
  · linarith [Int.lt_floor_add_one (a+U), Int.floor_le a]
  · linarith [Int.floor_le (a+U), Int.lt_floor_add_one a]

theorem area_upper (a b : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ((rect a b U V).card : ℝ) ≤ (U+1)*(V+1) := by
  rw [rect, card_product, Nat.cast_mul]
  exact mul_le_mul (side a hU).2 (side b hV).2 (by positivity) (by positivity)

theorem area_lower (a b : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu' : u ≤ U - 1) (hv : 0 ≤ v) (hv' : v ≤ V - 1) :
    u*v ≤ ((rect a b U V).card : ℝ) := by
  rw [rect,card_product,Nat.cast_mul]
  exact mul_le_mul (hu'.trans (side a hU).1) (hv'.trans (side b hV).1) hv (by positivity)

/-- Closed centered boxes for choosing representatives. -/
def box (U V t : ℝ) : Finset (ℤ × ℤ) :=
  Icc (-⌊t*U⌋) ⌊t*U⌋ ×ˢ Icc (-⌊t*V⌋) ⌊t*V⌋

@[simp] theorem mem_box : p ∈ box U V t ↔ |(p.1:ℝ)| ≤ t * U ∧ |(p.2:ℝ)| ≤ t * V := by
  simp only [box,mem_product,mem_Icc,abs_le]
  rw [neg_le,neg_le (a := ⌊t*V⌋),Int.le_floor,Int.le_floor,Int.le_floor,Int.le_floor,
    Int.cast_neg,Int.cast_neg,neg_le,neg_le (a := (p.2:ℝ))]

theorem zero_mem (hU : 0 ≤ U) (hV : 0 ≤ V) (ht : 0 ≤ t) : (0 : ℤ × ℤ) ∈ box U V t := by
  simp [mul_nonneg ht hU, mul_nonneg ht hV]

theorem box_mono (hU : 0 ≤ U) (hV : 0 ≤ V) (htu : t ≤ u) :
    box U V t ⊆ box U V u := by
  intro p hp
  exact mem_box.mpr ⟨(mem_box.mp hp).1.trans (mul_le_mul_of_nonneg_right htu hU),
    (mem_box.mp hp).2.trans (mul_le_mul_of_nonneg_right htu hV)⟩

theorem box_add (hp : p ∈ box U V t) (hq : q ∈ box U V u) :
    p + q ∈ box U V (t+u) := by
  rw [mem_box] at *
  simp only [Prod.fst_add, Prod.snd_add,Int.cast_add,add_mul]
  exact ⟨(abs_add_le _ _).trans (add_le_add hp.1 hq.1),
    (abs_add_le _ _).trans (add_le_add hp.2 hq.2)⟩

theorem box_neg (hp : p ∈ box U V t) : -p ∈ box U V t := by
  simpa using (mem_box.mp hp)

theorem side_centered (h : 0 ≤ U) :
    max 1 U ≤ ((Icc (-⌊U⌋) ⌊U⌋).card : ℝ) := by
  have h' := Int.floor_nonneg.mpr h
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  have h'' : (0:ℝ) ≤ ⌊U⌋ := by exact_mod_cast h'
  exact max_le (by linarith) (by linarith [Int.lt_floor_add_one U])

theorem volume (hU : 0 ≤ U) (hV : 0 ≤ V) (ht : 0 ≤ t) :
    max 1 (t*U) * max 1 (t*V) ≤ ((box U V t).card : ℝ) := by
  rw [box,card_product,Nat.cast_mul]
  exact mul_le_mul (side_centered (mul_nonneg ht hU)) (side_centered (mul_nonneg ht hV))
    (by positivity) (by positivity)

theorem rect_add (hp : p ∈ rect a b U V) (hq : q ∈ box u v t) :
    p + q ∈ rect (a-t*u) (b-t*v) (U+2*t*u) (V+2*t*v) := by
  rw [mem_rect] at hp ⊢
  rw [mem_box, abs_le, abs_le] at hq
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  constructor <;> constructor <;> linarith

end Plane

end BeyondBox.SignedTest
