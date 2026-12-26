module

public import BeyondBox.Thin.Heavy

/-!
# A class of factorizations and the primes available above it
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

open PrimeSum Buckets
open scoped ContDiff

def base (ε J : ℝ) := ε/2500 * J

structure Slice (ε J : ℝ) where
  y : ℝ
  z : ℝ
  q : ℝ
  room : 20 ≤ start ε J
  first : log (start ε J) ≤ y
  ordered : y ≤ z
  endpt : z ≤ (1-4*ε)*J
  step : z-y ≤ q
  span : z+10000*q = J
  left : log (start ε J) ≤ q
  big : 40000000000 ≤ q

variable (l : Slice ε J)

namespace Slice

def bottom := segment (start ε J) (exp l.y)
def current := segment (start ε J) (exp l.z)
def movable := segment (exp (l.z+l.q)) (exp (l.z+9999*l.q))
def fixed := l.bottom ∪ l.movable

def lo (i : BoxIndex) := exp (l.z+l.q*level i)
def hi (i : BoxIndex) := exp (l.z+l.q*(level i+1))
def bin (i : BoxIndex) := segment (l.lo i) (l.hi i)

theorem qp : 0 < l.q := by linarith [l.big]
theorem large : base ε J ≤ l.q := by unfold base; linarith [l.span,l.endpt]
include l in
theorem up : 0 < start ε J := by linarith [l.room]
theorem positive : 0 ≤ l.z := (log_nonneg (by linarith [l.room])).trans (l.first.trans l.ordered)
theorem lower : start ε J ≤ exp l.y := (log_le_iff_le_exp l.up).mp l.first
theorem ceiling : exp l.z ≤ stop ε J := exp_le_exp.mpr l.endpt

theorem band_le (hi : p ∈ l.movable) : exp l.z ≤ log p :=
  le_trans (exp_le_exp.mpr (le_add_of_nonneg_right l.qp.le)) (mem_segment.mp hi).2.1

theorem covered : l.bottom ⊆ l.current := by
  intro p h
  obtain ⟨hp,hl,hu⟩ := mem_segment.mp h
  exact mem_segment.mpr ⟨hp,hl,hu.trans_le (exp_le_exp.mpr l.ordered)⟩

theorem disjoint : Disjoint l.current l.movable := disjoint_left.mpr
  fun _ hp h => (mem_segment.mp hp).2.2.not_ge (l.band_le h)

theorem high (hi : p ∈ l.fixed) : p.Prime ∧ log p < exp (J-l.q) := by
  rcases mem_union.mp hi with h|h
  · obtain ⟨hp,_,hu⟩ := mem_segment.mp h
    exact ⟨hp,hu.trans_le (exp_le_exp.mpr (by linarith [l.ordered,l.span,l.qp]))⟩
  obtain ⟨hp,_,hu⟩ := mem_segment.mp h
  exact ⟨hp,hu.trans_le (exp_le_exp.mpr (by linarith [l.span]))⟩

theorem mass_move (mt : Mertens) : |mass l.movable - 9998*l.q| ≤ 2 := by
  have h₀ : 20 ≤ exp (l.z+l.q) := by linarith [add_one_le_exp (l.z+l.q),l.big,l.positive]
  have h₁ : exp (l.z+l.q) ≤ exp (l.z+9999*l.q) := exp_le_exp.mpr (by linarith [l.qp])
  have hh := (accuracy mt h₀ h₁).start
  rw [log_exp,log_exp,show l.z+9999*l.q-(l.z+l.q) = 9998*l.q by ring] at hh
  exact hh

theorem mass_fixed (mt : Mertens) : J-8*l.q ≤ mass l.fixed := by
  have ht := (accuracy mt l.room l.lower).start
  rw [log_exp] at ht
  change |mass l.bottom - _| ≤ 2 at ht
  have hh : mass l.fixed = mass l.bottom + mass l.movable :=
    sum_union (l.disjoint.mono_left l.covered)
  linarith [(abs_le.mp ht).1,(abs_le.mp (l.mass_move mt)).1,l.left,l.step,l.span,l.big]

end Slice

end Thin

end BeyondBox.Pairs
