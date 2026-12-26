module

public import BeyondBox.Examples.Large

/-!
# Constructing adjacent rational approximants from adaptive integer digits
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

abbrev Rule := ℕ → ℕ → ℕ → ℕ

structure Frame where
  old : ℤ
  last : ℕ
  num : ℤ
  den : ℕ

def Frame.advance (p : Frame) (b : ℕ) : Frame :=
  ⟨p.num,p.den,b*p.num+p.old,b*p.den+p.last⟩

def frame (F : Rule) : ℕ → Frame
  | 0 => ⟨1,0,0,1⟩
  | n+1 => let p := frame F n
           p.advance (4+F n p.last p.den)

def Frame.det (p : Frame) : ℤ := p.old*p.den-p.num*p.last

theorem Frame.reverse (p : Frame) (b : ℕ) : (p.advance b).det = -p.det := by
  simp only [det,advance,Nat.cast_add,Nat.cast_mul]
  ring

theorem signed (F : Rule) (n : ℕ) : |(frame F n).det| = 1 := by
  induction n with
  | zero => simp [frame,Frame.det]
  | succ n ih => rw [frame,Frame.reverse,abs_neg,ih]

theorem Frame.reduced {p : Frame} (h : |p.det| = 1) :
    IsCoprime p.num (p.den:ℤ) := by
  rcases le_total 0 p.det with h₁|h₁
  · rw [abs_of_nonneg h₁,det] at h
    exact ⟨-p.last,p.old,by linarith⟩
  rw [abs_of_nonpos h₁,det] at h
  exact ⟨p.last,-p.old,by linarith⟩

theorem positive (F : Rule) (n : ℕ) : 0 < (frame F n).den := by
  induction n with
  | zero => simp [frame]
  | succ n ih => simp only [frame,Frame.advance]; positivity

def sequence (F : Rule) (n : ℕ) : ℚ := Rat.mk' (frame F n).num (frame F n).den
  (positive F n).ne' (by
    have hh := Int.isCoprime_iff_gcd_eq_one.mp (Frame.reduced (signed F n))
    change (frame F n).num.natAbs.gcd ((frame F n).den:ℤ).natAbs = 1 at hh
    rw [Int.natAbs_natCast] at hh
    exact hh)

def prev (F : Rule) (n : ℕ) := (frame F n).last

theorem prev_next (F : Rule) (n : ℕ) : prev F (n+1) = (sequence F n).den := rfl

theorem recurrence (F : Rule) (n : ℕ) :
    (sequence F (n+1)).den = (4 + F n (prev F n) (sequence F n).den)*(sequence F n).den+
      prev F n := rfl

theorem chain (F : Rule) : Chain (sequence F) := by
  refine ⟨rfl,?_,?_⟩
  · intro n
    rw [recurrence,add_mul]
    omega
  intro n
  have hh := signed F (n+1)
  rw [Frame.det] at hh
  have hi : |(sequence F (n+1)).num*(sequence F n).den -
      (sequence F n).num*(sequence F (n+1)).den| = 1 := by
    rw [abs_sub_comm]; exact hh
  exact_mod_cast hi

end Examples

end Endpoint

end BeyondBox.Pairs
