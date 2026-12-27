module

public import BeyondBox.Examples.Digits

/-!
# Rational weighted continued-fraction trees and their accessible nodes
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


/-- The alphabet and transition probabilities after n digits.
The arguments of w are depth, previous denominator, current denominator, new digit. -/
structure Law where
  B : ℕ → ℕ
  Bpos : ∀ n, 0 < B n
  w : ℕ → ℕ → ℕ → ℕ → ℚ
  pos : ∀ n d q, 0 < q → d ≤ q → ∀ j ∈ Icc 1 (B n), 0 < w n d q j
  total : ∀ n d q, 0 < q → d ≤ q → ∑ j ∈ Icc 1 (B n), w n d q j = 1

def Law.Valid (A : Law) (f : ℕ → ℕ) : Prop := ∀ n, f n ∈ Icc 1 (A.B n)

def start : Frame := ⟨1, 0, 0, 1⟩

def cf (f : ℕ → ℕ) : ℕ → Frame
  | 0 => start
  | n+1 => (cf f n).advance (f n)

def frac (p : Frame) : ℚ := Rat.divInt p.num p.den

def rat (f : ℕ → ℕ) (n : ℕ) : ℚ := frac (cf f n)

structure Sound (p : Frame) : Prop where
  det : |p.det| = 1
  pos : 0 < p.den
  last : p.last ≤ p.den

theorem sound_start : Sound start := by
  constructor <;> norm_num [start,Frame.det]

theorem Sound.advance {p : Frame} (h : Sound p) {j : ℕ} (hj : 1 ≤ j) :
    Sound (p.advance j) := by
  have hv := Nat.le_mul_of_pos_left p.den hj
  have hp := h.pos
  refine ⟨by rw [Frame.reverse, abs_neg, h.det], ?_, ?_⟩ <;>
    simp only [Frame.advance] <;> omega

theorem cf_sound {A : Law} {f : ℕ → ℕ} (h : A.Valid f) (n : ℕ) : Sound (cf f n) := by
  induction n with
  | zero => exact sound_start
  | succ n ih => exact ih.advance (mem_Icc.mp (h n)).1

/-- The conditional measure of a prefix is the width of its address interval. -/
structure Node where
  level : ℕ
  p : Frame
  left : ℚ
  mass : ℚ

def root : Node := ⟨0, start, 0, 1⟩

namespace Law

variable (A : Law)

def kids (v : Node) := Icc 1 (A.B v.level)

def weight (v : Node) (j : ℕ) := A.w v.level v.p.last v.p.den j

def cut (v : Node) (k : ℕ) := v.left + v.mass * ∑ j ∈ Icc 1 k, A.weight v j

def child (v : Node) (j : ℕ) : Node :=
  ⟨v.level+1, v.p.advance j, A.cut v (j-1), v.mass * A.weight v j⟩

inductive Legal (A : Law) : Node → Prop
  | root : Legal A root
  | step {v : Node} (h : Legal A v) {j : ℕ} (hj : j ∈ A.kids v) :
      Legal A (A.child v j)

variable {A} {v : Node} {j : ℕ}

theorem Legal.sound (h : A.Legal v) : Sound v.p := by
  induction h with
  | root => exact sound_start
  | step _ hj ih => exact ih.advance (mem_Icc.mp hj).1

theorem Legal.weight_pos (h : A.Legal v) (hj : j ∈ A.kids v) : 0 < A.weight v j :=
  A.pos _ _ _ h.sound.pos h.sound.last _ hj

theorem Legal.weight_sum (h : A.Legal v) : ∑ j ∈ A.kids v, A.weight v j = 1 :=
  A.total _ _ _ h.sound.pos h.sound.last

theorem Legal.mass_pos (h : A.Legal v) : 0 < v.mass := by
  induction h with
  | root => exact zero_lt_one
  | step h hj ih => exact mul_pos ih (h.weight_pos hj)

theorem Legal.mass_sum (h : A.Legal v) :
    ∑ j ∈ A.kids v, (A.child v j).mass = v.mass := by
  change ∑ j ∈ A.kids v, v.mass * A.weight v j = _
  rw [← Finset.mul_sum,h.weight_sum,mul_one]

theorem Legal.kids_nonempty (_h : A.Legal v) : (A.kids v).Nonempty := by
  exact ⟨1,mem_Icc.mpr ⟨le_rfl,A.Bpos _⟩⟩

end Law

end BeyondBox.DigitPath
