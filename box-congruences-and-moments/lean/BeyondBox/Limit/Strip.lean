module

public import BeyondBox.Limit.Scale

/-!
# Inscribed and circumscribed rectangles in one strip of the triangle
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}

variable {s z d e : ℝ} {n : ℕ}

def triangle (x y : ℝ) := x < y ∧ x+y ≤ 2

def cut (t x y : ℝ) := if x ≤ t ∧ triangle x y then (1:ℝ) else 0

def origin (a b x y : ℝ) := if 0 < x ∧ x ≤ a ∧ 0 < y ∧ y ≤ b then (1:ℝ) else 0

def strip (s t z x y : ℝ) := if 0 < x ∧ s < x ∧ x ≤ t ∧ 0 < y ∧ z < y ∧ y ≤ 2-z
  then (1:ℝ) else 0

theorem base (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ 2) (hv : b ≤ 2) :
    Step 2 (origin a b) (a*b) := by
  rcases ha.eq_or_lt with h|ha
  · rw [← h,zero_mul,show origin 0 b = fun _ _ => 0 by funext x y; unfold origin; split <;> grind]
    exact Step.zero
  rcases hb.eq_or_lt with h|hb
  · rw [← h,mul_zero,show origin a 0 = fun _ _ => 0 by funext x y; unfold origin; split <;> grind]
    exact Step.zero
  exact Step.corner a b ha hb hu hv

theorem strip_step (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ 1)
    (hz : 0 ≤ z) (hv : z ≤ 1) :
    Step 2 (strip s t z) ((t-s)*(2-2*z)) := by
  have hi : strip s t z = (fun x y => (origin t (2-z) x y - origin s (2-z) x y) -
      (origin t z x y - origin s z x y)) := by
    funext x y
    unfold strip origin
    grind
  rw [hi,show (t-s)*(2-2*z) = (t*(2-z)-s*(2-z)) - (t*z-s*z) by ring]
  apply Step.sub <;> apply Step.sub <;> apply base <;> linarith

theorem one_strip (ht : s ≤ t) (hx : 0 < x) (hy : 0 < y) :
    cut s x y + strip s t t x y ≤ cut t x y ∧ cut t x y ≤ cut s x y + strip s t s x y := by
  unfold cut strip triangle
  grind

end Limit

end BeyondBox.Pairs
