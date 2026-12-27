module

public import Mathlib.NumberTheory.Pell
public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Real embeddings of the quadratic order and a positive Pell unit
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d : ℕ}

/-- The embedding carrying the radical to its nonnegative real value. -/
def posEmb : ℤ√(d : ℤ) →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt d, by simp⟩

/-- The conjugate embedding. -/
def negEmb : ℤ√(d : ℤ) →+* ℝ :=
  Zsqrtd.lift ⟨-Real.sqrt d, by simp⟩

theorem posEmb_def (z : ℤ√(d : ℤ)) : posEmb z = z.re + Real.sqrt d * z.im := by
  simp only [posEmb, Zsqrtd.lift_apply_apply, mul_comm]

theorem negEmb_def (z : ℤ√(d : ℤ)) : negEmb z = z.re - Real.sqrt d * z.im := by
  simp [negEmb, sub_eq_add_neg, mul_comm]

@[simp] theorem posEmb_star (z : ℤ√(d : ℤ)) : posEmb (star z) = negEmb z := by
  simp [posEmb_def, negEmb_def, sub_eq_add_neg]

@[simp] theorem negEmb_star (z : ℤ√(d : ℤ)) : negEmb (star z) = posEmb z := by
  simp [posEmb_def, negEmb_def]

theorem emb_add (z : ℤ√(d : ℤ)) : posEmb z + negEmb z = 2 * z.re := by
  rw [posEmb_def, negEmb_def]
  ring

theorem emb_sub (z : ℤ√(d : ℤ)) : posEmb z - negEmb z = 2 * Real.sqrt d * z.im := by
  rw [posEmb_def, negEmb_def]
  ring

theorem emb_mul (z : ℤ√(d : ℤ)) :
    posEmb z * negEmb z = ((z.re ^ 2 - (d : ℤ) * z.im ^ 2 : ℤ) : ℝ) := by
  rw [posEmb_def, negEmb_def]
  push_cast
  linear_combination - (z.im : ℝ)^2 * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)

theorem int_nonsquare (hs : ¬ IsSquare d) : ¬ IsSquare (d : ℤ) := by
  rintro ⟨a, ha⟩
  apply hs
  exact ⟨a.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs ha⟩

theorem posEmb_injective (hs : ¬ IsSquare d) : Function.Injective (posEmb (d := d)) :=
  Zsqrtd.lift_injective _ (fun a ha => int_nonsquare hs ⟨a, ha⟩)

theorem negEmb_injective (hs : ¬ IsSquare d) : Function.Injective (negEmb (d := d)) :=
  Zsqrtd.lift_injective _ (fun a ha => int_nonsquare hs ⟨a, ha⟩)

/-- Pell's theorem in the order, with the two real embeddings. -/
theorem pell_exists (hd : 0 < d) (hs : ¬ IsSquare d) :
    ∃ z : ℤ√(d : ℤ), 1 < z.re ∧ 0 < z.im ∧ 1 < posEmb z ∧ posEmb z * negEmb z = 1 ∧
      z.re ^ 2 - (d : ℤ) * z.im ^ 2 = 1 := by
  obtain ⟨u, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (Int.natCast_pos.mpr hd) (int_nonsquare hs)
  let z : ℤ√(d : ℤ) := ⟨u.x, u.y⟩
  have hz : z.re ^ 2 - (d : ℤ) * z.im ^ 2 = 1 := u.prop
  refine ⟨z, hx, hy, ?_, by rw [emb_mul, hz, Int.cast_one], hz⟩
  rw [posEmb_def]
  exact lt_add_of_lt_of_nonneg (by exact_mod_cast (show 1 < z.re from hx))
    (mul_nonneg (Real.sqrt_nonneg _) (Int.cast_nonneg hy.le))

/-- Twisted difference of radical coefficients. -/
theorem twist (a z : ℤ√(d : ℤ)) :
    ((a * z).im : ℝ) - posEmb a * z.im = a.im * negEmb z := by
  rw [posEmb_def, negEmb_def, Zsqrtd.im_mul]
  push_cast
  ring

end BeyondBox.DoublePell
