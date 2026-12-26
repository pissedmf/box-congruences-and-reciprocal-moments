module

public import BeyondBox.Sieve.Scale

/-!
# The union of the 9998 bins is one half-open segment
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

open Buckets PrimeSum

def medium (q : ℝ) := segment (exp q) (Y q)

theorem prime {p : ℕ} (h : p ∈ medium q) : p.Prime := (mem_segment.mp h).1

theorem ceiling {p : ℕ} (h : p ∈ medium q) : log p ≤ Y q := (mem_segment.mp h).2.2.le

theorem covers (hq : 0 ≤ q) (j : BoxIndex) : primes q j ⊆ medium q := by
  intro p h
  obtain ⟨hp,hl,hu⟩ := mem_segment.mp h
  refine mem_segment.mpr ⟨hp,le_trans ?_ hl,hu.trans_le ?_⟩
  · exact exp_le_exp.mpr (le_mul_of_one_le_right hq (by unfold level; simp))
  have hh : level j + 1 ≤ 9999 := by
    unfold level
    exact_mod_cast (show j.val+1+1 ≤ 9999 by omega)
  rw [Y,mul_comm (9999:ℝ)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hq)

theorem which (hq : 0 < q) {p : ℕ} (hp : p ∈ medium q) : ∃ j, p ∈ primes q j := by
  obtain ⟨hpr,hl,hu⟩ := mem_segment.mp hp
  have ht := (exp_pos _).trans_le hl
  let r := log (log p)/q
  have hr : 1 ≤ r := (one_le_div hq).mpr ((le_log_iff_exp_le ht).mpr hl)
  have hr' : r < 9999 := (div_lt_iff₀ hq).mpr ((log_lt_iff_lt_exp ht).mpr hu)
  have hn : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa)
  have hm : ⌊r⌋₊ < 9999 := Nat.floor_lt (by linarith) |>.mpr (by push_cast; exact hr')
  let j : BoxIndex := ⟨⌊r⌋₊-1,by omega⟩
  have he : level j = ⌊r⌋₊ := by
    change ((⌊r⌋₊-1:ℕ):ℝ) + 1 = _
    rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
  refine ⟨j,mem_segment.mpr ⟨hpr,?_,?_⟩⟩
  · rw [lower,he,mul_comm,← le_log_iff_exp_le ht]
    exact (le_div_iff₀ hq).mp (Nat.floor_le (by linarith : 0 ≤ r))
  rw [Buckets.upper,he,mul_comm,← log_lt_iff_lt_exp ht]
  exact (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one r)

theorem total (h : Mertens) (hq : 20 ≤ q) : |mass (medium q) - 9998*q| ≤ 2 := by
  have hh : exp q ≤ Y q := exp_le_exp.mpr (by linarith)
  have he := (accuracy h (show 20 ≤ exp q by linarith [add_one_le_exp q]) hh).start
  rw [Y,log_exp,log_exp,show 9999*q-q=9998*q by ring] at he
  exact he

end Size

end BeyondBox.Pairs
