module

public import BeyondBox.Pairs.Root

/-!
# The mean supremum estimate with a scale-independent constant
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

open Octet

namespace Experiment

variable {R : Experiment ι} {B : Band n} {s : Finset ℤ} {a : ℤ → ℂ} {C : ℝ}

variable (E : R.Effective B)
include E

/-- A shift may be chosen after seeing every draw. -/
theorem Effective.mean {P b : ℝ} (hp : 0 < P)
    (hh : B.H = P * exp (B.q*(1-b))) (hb : 0 ≤ b) (hn : 9997 ≤ b + n)
    (x : R.Sample → ℝ) (hs : localized B s)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ C * B.H / P^2) :
    R.law.avg (fun w => ‖poly s (R.filterCoeff a w) (x w)‖) ≤
      majorant n C * exp (-10080*B.q) := by
  have hm := majorant_ge n C
  apply le_of_pow_le_pow_left₀ (show (16:ℕ) ≠ 0 by decide) (by positivity)
  exact (R.law.sixteenth _).trans ((E.moment x hs ha).trans (shrink hp hh hb hn))

end Experiment

/-- Bins are numbered 1 through 9998. -/
abbrev BoxIndex := Fin 9998
abbrev Block := Fin 10001

def depth (m : ℕ) := 9997 - m

def select (m : ℕ) : Fin (depth m) ↪ BoxIndex where
  toFun i := ⟨m+1+i.val,by have h := i.isLt; unfold depth at h; omega⟩
  inj' := by
    intro i j hij
    have h : m + 1 + i.val = m + 1 + j.val := congrArg Fin.val hij
    exact Fin.ext (Nat.add_left_cancel h)

def level (j : BoxIndex) : ℝ := j.val + 1

theorem select_level (m : ℕ) (i : Fin (depth m)) :
    level (select m i) = (m:ℝ)+2+i.val := by
  simp [select,level]
  ring

theorem depth_add (m : ℕ) : (9997:ℝ) ≤ (m:ℝ) + depth m := by
  exact_mod_cast (show 9997 ≤ m + depth m from by unfold depth; omega)

end BeyondBox.Pairs
