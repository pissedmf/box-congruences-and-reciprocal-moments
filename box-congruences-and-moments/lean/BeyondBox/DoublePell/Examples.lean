module

public import BeyondBox.DoublePell.NormTwo

/-!
# The radical examples and the explicit pair for the square root of two
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

/-- Two-sided comparison with the inverse rank. -/
def InverseGaps (α : ℝ) : Prop :=
  ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
    c / N ≤ δ α N ∧ δ α N ≤ B / N

theorem radical_gaps {d : ℕ} (hd : 0 < d) (hs : ¬ IsSquare d) (hw : NormTwo d) :
    InverseGaps (Real.sqrt d) := by
  have hf : InField d (Real.sqrt d) :=
    inField_iff.mpr ⟨0,1,by simp⟩
  have hb : InField d 1 := inField_iff.mpr ⟨1,0,by simp⟩
  exact billiard_norm_two hd hs (by positivity) (irrational_sqrt_natCast_iff.mpr hs)
    hf hw (show (0:ℚ) < 1 by norm_num) hb one_ne_zero (by simp)

theorem sqrt_two : InverseGaps (Real.sqrt 2) := by
  have hw : NormTwo 2 := ⟨2,1,by norm_num⟩
  have hs : ¬ IsSquare (2:ℕ) := by
    rintro ⟨n,h⟩
    rcases le_or_gt n 1 with hn | hn <;> nlinarith
  simpa using radical_gaps (by decide) hs hw

theorem sqrt_seven : InverseGaps (Real.sqrt 7) := by
  have hw : NormTwo 7 := ⟨3,1,by norm_num⟩
  have hs : ¬ IsSquare (7:ℕ) := by
    rintro ⟨n,h⟩
    rcases le_or_gt n 2 with hn | hn <;> nlinarith
  simpa using radical_gaps (by decide) hs hw

theorem sqrt_fourteen : InverseGaps (Real.sqrt 14) := by
  have hw : NormTwo 14 := ⟨4,1,by norm_num⟩
  have hs : ¬ IsSquare (14:ℕ) := by
    rintro ⟨n,h⟩
    rcases le_or_gt n 3 with hn | hn <;> nlinarith
  simpa using radical_gaps (by decide) hs hw

/-- The integral orbit used for the explicit square-root-of-two pair. -/
def sqrtOrbit (n : ℕ) : ℤ√((2:ℕ) : ℤ) := ⟨2,1⟩ * (⟨3,2⟩ : ℤ√((2:ℕ) : ℤ))^n

theorem orbit_step (n : ℕ) :
    (sqrtOrbit (n+1)).re = 3*(sqrtOrbit n).re + 4*(sqrtOrbit n).im ∧
    (sqrtOrbit (n+1)).im = 2*(sqrtOrbit n).re + 3*(sqrtOrbit n).im := by
  rw [show sqrtOrbit (n+1) = sqrtOrbit n * ⟨3,2⟩ by
    unfold sqrtOrbit; rw [pow_succ,mul_assoc]]
  rw [Zsqrtd.re_mul,Zsqrtd.im_mul]
  norm_num
  constructor <;> ring

theorem orbit_spec (n : ℕ) :
    0 < (sqrtOrbit n).re ∧ 1 ≤ (sqrtOrbit n).im ∧
      (sqrtOrbit n).re^2 - 2*(sqrtOrbit n).im^2 = 2 := by
  induction n with
  | zero => norm_num [sqrtOrbit]
  | succ n ih =>
    rw [(orbit_step n).1,(orbit_step n).2]
    exact ⟨by omega,by omega,by linear_combination ih.2.2⟩

/-- Exact signed gap and positivity of all four coordinates at every positive step. -/
theorem sqrt_two_pair (n : ℕ) (hn : 0 < n) :
    let x := (sqrtOrbit n).re
    let y := (sqrtOrbit n).im
    0 < x+2*y ∧ 0 < x+3 ∧ 0 < (x-2*y).natAbs ∧ 0 < 3*x+1 ∧
      level (Real.sqrt 2) (x+2*y).natAbs (x+3).natAbs -
        level (Real.sqrt 2) (x-2*y).natAbs (3*x+1).natAbs =
      -4*((x : ℝ)-Real.sqrt 2*y)^2 := by
  let x := (sqrtOrbit n).re
  let y := (sqrtOrbit n).im
  have h : 0 < x ∧ 1 ≤ y ∧ x^2 - 2*y^2 = 2 := orbit_spec n
  have hy : 2 ≤ y := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hj := orbit_spec j
    unfold y
    rw [(orbit_step j).2]
    omega
  have hne : x - 2*y ≠ 0 := by
    intro hz
    have he := h.2.2
    rw [sub_eq_zero.mp hz] at he
    nlinarith
  refine ⟨by omega,by omega,Int.natAbs_pos.mpr hne,by omega,?_⟩
  have he : (x : ℝ)^2 - 2*(y : ℝ)^2 = 2 := by exact_mod_cast h.2.2
  dsimp only [level]
  simp only [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  push_cast
  unfold x y at he
  linear_combination -4*he + 4*((sqrtOrbit n).im : ℝ)^2 *
    Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)

end BeyondBox.DoublePell
