module

public import BeyondBox.Intervals.Ordered

/-!
# Pairs crossing the cut of the circle
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

def point (x : ℝ) (i : ℕ) := Int.fract (x*(i:ℝ)^2)

theorem point_range (x : ℝ) (i : ℕ) : point x i ∈ Set.Ico (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

def displacement (x : ℝ) (v : ℕ × ℕ) := |point x v.2 - point x v.1|

def border (N : ℕ) (s x : ℝ) :=
  (segmentN N).filter fun i => inside x (-((s+1)/N)) (2*(s+1)/N) (i^2)

theorem near_card (N : ℕ) (s x : ℝ) :
    ((border N s x).card:ℝ) = near N (s+1) x := by
  rw [border,← sum_boole]
  rfl

theorem border_mem (hN : 0 < N) (hi : i ∈ segmentN N)
    (hz : ∃ z : ℤ, |point x i-z| ≤ s/N) : i ∈ border N s x := by
  obtain ⟨z,hz⟩ := hz
  refine mem_filter.mpr ⟨hi,in_near.mpr ⟨⌊x*(i:ℝ)^2⌋ + z,?_⟩⟩
  have ht : s/N < (s+1)/N := div_lt_div_of_pos_right (by linarith) (by positivity)
  unfold point Int.fract at hz
  rw [abs_le] at hz
  rw [Int.cast_add]
  constructor <;> linarith

theorem endpoints (ha : a ∈ Set.Ico (0:ℝ) 1) (hb : b ∈ Set.Ico (0:ℝ) 1)
    {z : ℤ} (h : |b-a-z| ≤ t) (hn : ¬ |b-a| ≤ t) :
    (∃ k : ℤ, |a-k| ≤ t) ∧ ∃ l : ℤ, |b-l| ≤ t := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have ht : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    rw [abs_le] at h
    refine ⟨⟨1,?_⟩,⟨0,?_⟩⟩ <;> norm_num [abs_le] <;>
      constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  · exact False.elim (hn (by simpa [hz] using h))
  have ht : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  rw [abs_le] at h
  refine ⟨⟨0,?_⟩,⟨1,?_⟩⟩ <;> norm_num [abs_le] <;>
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem rewrite_near {i : ℕ × ℕ} (hi : i ∈ index N) :
    Limit.near_zero x s N (gap i) ↔
      ∃ z : ℤ, |point x i.2-point x i.1-z| ≤ s/N := by
  have ht := (index_mem.mp hi).2.1
  let k := ⌊x*(i.2:ℝ)^2⌋ - ⌊x*(i.1:ℝ)^2⌋
  have he : point x i.2-point x i.1 = x*(gap i:ℝ)-k := by
    unfold point gap k Int.fract
    rw [Nat.cast_sub (Nat.pow_le_pow_left ht.le _)]
    push_cast
    ring
  simp only [Limit.near_zero,he]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z-k,by rw [Int.cast_sub z k,sub_sub_sub_cancel_right]; exact hz⟩
  rintro ⟨z,hz⟩
  exact ⟨k+z,by rw [Int.cast_add,← sub_sub]; exact hz⟩

end Spectrum

end BeyondBox.Pairs
