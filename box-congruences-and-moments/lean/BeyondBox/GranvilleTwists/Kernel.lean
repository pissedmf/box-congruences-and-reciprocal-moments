module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Rat.Squarefree
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Signed squarefree parts of polynomial values
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

theorem splitSquare (x : ℤ) :
    ∃ d : ℤ, Squarefree d ∧ ∃ m : ℕ, x = d * m ^ 2 := by
  obtain ⟨b, d, h, hd⟩ := exists_sq_mul_squarefree x
  refine ⟨d, hd, b.natAbs, ?_⟩
  have habs : |b| ^ 2 = b ^ 2 := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_nonpos hb, neg_sq]
  simpa [mul_comm, habs] using h.symm

/-- The signed squarefree part. Only nonzero polynomial values are counted. -/
def kernel (x : ℤ) : ℤ := (splitSquare x).choose

def squarePart (x : ℤ) : ℕ := (splitSquare x).choose_spec.2.choose

theorem kernel_squarefree (x : ℤ) : Squarefree (kernel x) := (splitSquare x).choose_spec.1

theorem decomp (x : ℤ) : x = kernel x * (squarePart x : ℤ)^2 :=
  (splitSquare x).choose_spec.2.choose_spec

theorem natAbs_decomp (x : ℤ) :
    x.natAbs = (kernel x).natAbs * (squarePart x)^2 := by
  simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (decomp x)

theorem part_pos {x : ℤ} (hx : x ≠ 0) : 0 < squarePart x := by
  by_contra! h
  exact hx (by simpa [Nat.eq_zero_of_le_zero h] using decomp x)

theorem kernel_unique {x d : ℤ} {q : ℚ} (hd : Squarefree d) (hq : q ≠ 0)
    (h : (x : ℚ) = d * q^2) : d = kernel x := by
  refine Rat.sq_mul_squarefree_unique hd (kernel_squarefree x) q (squarePart x) hq ?_
  rw [mul_comm, ← h, mul_comm]
  exact_mod_cast decomp x

theorem part_unique {x d : ℤ} {m : ℕ} (hx : x ≠ 0) (hd : Squarefree d)
    (h : x = d * (m : ℤ)^2) : m = squarePart x := by
  have hm : m ≠ 0 := fun h0 ↦ hx (by simpa [h0] using h)
  have he : d = kernel x := kernel_unique (q := m) hd (by exact_mod_cast hm) (by exact_mod_cast h)
  rw [he] at h
  have heq := mul_left_cancel₀ (kernel_squarefree x).ne_zero (h.symm.trans (decomp x))
  have hn : m ^ 2 = squarePart x ^ 2 := by exact_mod_cast heq
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) hn

theorem sq_dvd_iff {x : ℤ} (hx : x ≠ 0) (m : ℕ) :
    (m : ℤ)^2 ∣ x ↔ m ∣ squarePart x := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨squarePart y, (part_unique hx (kernel_squarefree y) ?_).symm⟩
    calc
      x = (m : ℤ)^2 * y := hy
      _ = (m : ℤ)^2 * (kernel y * (squarePart y : ℤ)^2) := congrArg _ (decomp y)
      _ = _ := by push_cast; ring
  · intro h
    rw [decomp x]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by exact_mod_cast h) _) _

/-- A rational rescaling by a nonzero square preserves the signed kernel. -/
theorem kernel_scale {x y : ℤ} {q : ℚ} (hx : x ≠ 0) (hq : q ≠ 0)
    (h : (y : ℚ) = x * q^2) : kernel x = kernel y := by
  have hp : (squarePart x : ℚ) ≠ 0 := by exact_mod_cast (part_pos hx).ne'
  refine kernel_unique (kernel_squarefree x) (mul_ne_zero hp hq) ?_
  rw [h, mul_pow, ← mul_assoc]
  exact congrArg (· * q^2) (by exact_mod_cast decomp x)

/-- Equal kernels produce an actual square root of the product. -/
theorem square_lift {x y : ℤ} (h : kernel x = kernel y) :
    ∃ z : ℤ, z^2 = x * y := by
  refine ⟨kernel x * squarePart x * squarePart y, ?_⟩
  symm
  calc
    x * y = (kernel x * (squarePart x : ℤ)^2) * (kernel y * (squarePart y : ℤ)^2) :=
      congrArg₂ (· * ·) (decomp x) (decomp y)
    _ = _ := by rw [h]; ring

end BeyondBox.GranvilleTwists
