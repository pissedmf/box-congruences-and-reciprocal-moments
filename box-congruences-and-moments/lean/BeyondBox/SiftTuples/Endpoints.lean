module

public import BeyondBox.SiftTuples.Tensor
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Arbitrary real endpoints and the cost of replacing counts by lengths
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- Largest integer below x, with equality allowed only for a closed endpoint. -/
def endpoint (x : ℝ) (closed : Bool) : ℕ :=
  if closed then ⌊x⌋₊ else ⌈x⌉₊ - 1

theorem endpoint_iff {x : ℝ} (hx : 0 < x) (c : Bool) (n : ℕ) :
    n ≤ endpoint x c ↔ if c then (n:ℝ) ≤ x else (n:ℝ) < x := by
  cases c
  · have h : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
    simp only [endpoint, Bool.false_eq_true, ite_false, ← Nat.lt_ceil]
    omega
  · simp only [endpoint, ite_true, Nat.le_floor_iff hx.le]

theorem endpoint_range {x : ℝ} (hx : 0 < x) (c : Bool) :
    (endpoint x c : ℝ) ≤ x ∧ x ≤ (endpoint x c : ℝ) + 1 := by
  have h := (endpoint_iff hx c _).mp le_rfl
  have h' := mt (endpoint_iff hx c (endpoint x c + 1)).mpr (Nat.not_succ_le_self _)
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.cast_add, Nat.cast_one] at *
    <;> constructor <;> linarith

/-- Both endpoint conventions, including empty and singleton intervals. -/
theorem integer_interval {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (l u : Bool) :
    ∃ a b : ℕ, a ≤ b ∧
      (∀ n : ℕ, n ∈ Ioc a b ↔
        (if l then x ≤ (n:ℝ) else x < (n:ℝ)) ∧
        (if u then (n:ℝ) ≤ y else (n:ℝ) < y)) ∧
      |((b:ℝ) - a) - (y - x)| ≤ 1 := by
  let a := endpoint x (!l)
  let b := endpoint y u
  have hy₀ := hx.trans_le hy
  refine ⟨a, max a b, le_max_left _ _, ?_, ?_⟩
  · intro n
    have ha : a < n ↔ if l then x ≤ (n:ℝ) else x < (n:ℝ) := by
      rw [← not_le, endpoint_iff hx]
      cases l <;> simp
    have hb := endpoint_iff hy₀ u n
    change n ∈ Ioc a (max a b) ↔ _ ∧ _
    rw [mem_Ioc, ← ha, ← hb]
    change (a < n ∧ n ≤ max a b) ↔ (a < n ∧ n ≤ b)
    omega
  · have ha : (a:ℝ) ≤ x ∧ x ≤ (a:ℝ)+1 := endpoint_range hx _
    have hb : (b:ℝ) ≤ y ∧ y ≤ (b:ℝ)+1 := endpoint_range hy₀ _
    rcases le_total a b with h | h
    · rw [max_eq_right h, abs_le]
      constructor <;> linarith
    · rw [max_eq_left h, abs_le]
      have h' : (b:ℝ) ≤ a := by exact_mod_cast h
      constructor <;> linarith

/-- No relative error is needed for the volume of a short subbox. -/
theorem length_product_error {ι : Type*} [Fintype ι] (u v H : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) (H i)) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) (H i))
    (h : ∀ i, |u i - v i| ≤ 1) :
    |(∏ i, u i) - ∏ i, v i| ≤ ∑ i, ∏ j ∈ univ.erase i, H j := by
  have he := tensor_error (X := fun _ : ι => Unit)
    (f := fun i _ => u i) (g := fun i _ => v i) (H := H) (E := fun _ => 1)
    (fun i _ => (hu i).1) (fun i _ => (hv i).1)
    (fun i => by simpa using (hu i).2)
    (fun i => by simpa using (hv i).2)
    (fun i => by simpa using h i)
  simpa [independent] using he

end BeyondBox.SiftTuples
