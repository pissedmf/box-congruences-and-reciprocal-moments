module

public import BeyondBox.Adaptive.Slice

/-!
# Partition of the movable primes into the Fourier intervals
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

namespace Slice

variable (l : Slice ε J)

theorem low (j : BoxIndex) : exp (l.z+l.q) ≤ l.lo j :=
  exp_le_exp.mpr (add_le_add_right
    (le_mul_of_one_le_right l.qp.le (by unfold level; simp)) _)

theorem large_low (j : BoxIndex) : exp (l.q*level j) ≤ l.lo j :=
  exp_le_exp.mpr (le_add_of_nonneg_left l.positive)

theorem bin_le (j : BoxIndex) : l.bin j ⊆ l.movable := by
  intro p h
  obtain ⟨hp,hl,hu⟩ := mem_segment.mp h
  refine mem_segment.mpr ⟨hp,(l.low j).trans hl,hu.trans_le ?_⟩
  have hh : level j + 1 ≤ 9999 := by
    unfold level
    exact_mod_cast (show j.val+1+1 ≤ 9999 by omega)
  unfold hi
  rw [mul_comm (9999:ℝ)]
  exact exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left hh l.qp.le) _)

theorem which (hp : p ∈ l.movable) : ∃ j, p ∈ l.bin j := by
  obtain ⟨hpr,hl,hu⟩ := mem_segment.mp hp
  have ht := (exp_pos _).trans_le hl
  let t := (log (log p)-l.z)/l.q
  have hr : 1 ≤ t := (one_le_div l.qp).mpr (by linarith [(le_log_iff_exp_le ht).mpr hl])
  have hr' : t < 9999 := (div_lt_iff₀ l.qp).mpr (by linarith [(log_lt_iff_lt_exp ht).mpr hu])
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa)
  have hm : ⌊t⌋₊ < 9999 := Nat.floor_lt (by linarith) |>.mpr (by push_cast; exact hr')
  let j : BoxIndex := ⟨⌊t⌋₊-1,by omega⟩
  have he : level j = ⌊t⌋₊ := by
    change ((⌊t⌋₊-1:ℕ):ℝ) + 1 = _
    rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
  refine ⟨j,mem_segment.mpr ⟨hpr,?_,?_⟩⟩
  · rw [lo,he,← le_log_iff_exp_le ht]
    linarith [(le_div_iff₀ l.qp).mp (Nat.floor_le (by linarith : 0 ≤ t))]
  rw [hi,he,← log_lt_iff_lt_exp ht]
  linarith [(div_lt_iff₀ l.qp).mp (Nat.lt_floor_add_one t)]

theorem separate (j k : BoxIndex) (p : ℕ)
    (hj : p ∈ l.bin j) (hk : p ∈ l.bin k) : j = k := by
  have hn (a b : BoxIndex) (ha : p ∈ l.bin a) (hb : p ∈ l.bin b) : b ≤ a := by
    by_contra! hab
    have he : level a + 1 ≤ level b := by
      unfold level
      exact add_le_add_left (by exact_mod_cast (show a.val+1 ≤ b.val from hab)) _
    have hl : l.hi a ≤ l.lo b := exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_left he l.qp.le) _)
    exact ((mem_segment.mp ha).2.2.trans_le hl).not_ge (mem_segment.mp hb).2.1
  exact le_antisymm (hn _ _ hk hj) (hn _ _ hj hk)

theorem accurate (mt : Mertens) (j : BoxIndex) : Accurate (l.bin j) (l.lo j) (l.hi j) 2 := by
  refine accuracy mt (le_trans ?_ (l.low j)) (exp_le_exp.mpr (by linarith [l.qp]))
  linarith [add_one_le_exp (l.z+l.q),l.big,l.positive]

theorem exact_width (mt : Mertens) (j : BoxIndex) : |mass (l.bin j) - l.q| ≤ 2 := by
  have h := (l.accurate mt j).start
  rw [lo,hi,log_exp,log_exp,show l.z+l.q*(level j+1)-(l.z+l.q*level j) = l.q by ring] at h
  exact h

end Slice

end Thin

end BeyondBox.Pairs
