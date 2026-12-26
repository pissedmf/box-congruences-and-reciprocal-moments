module

public import BoxMoments.Analysis.Powers

/-!
# A bounded partition avoiding all short zero sums

For a fixed length s, the colour is the strip containing s times the least
representative divided by p. We record the strips at every length through k.
There is no need to choose an orientation or forbid repeated terms.
-/

@[expose] public section

open Finset

namespace BeyondBox

variable {p k : ℕ} [Fact p.Prime]

/-- Values at indices s = 1,...,k are in the smaller range 0,...,s-1. -/
def strips (k : ℕ) (z : ZMod p) (i : Fin k) : Fin k :=
  ⟨((i.val + 1) * z.val) / p,
    lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
      (Nat.mul_lt_mul_of_pos_left z.val_lt (Nat.succ_pos _))) i.isLt⟩

theorem strip_bounds (hk : k < p) (z : ZMod p) (hz : z ≠ 0) (i : Fin k) :
    (strips k z i).val * p < (i.val + 1) * z.val ∧
      (i.val + 1) * z.val < ((strips k z i).val + 1) * p := by
  have hp : p.Prime := Fact.out
  constructor
  · apply lt_of_le_of_ne (Nat.div_mul_le_self _ _)
    intro he
    have h : p ∣ (i.val + 1) * z.val := he ▸ dvd_mul_left p (strips k z i).val
    rcases hp.dvd_mul.mp h with h | h
    · exact (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (lt_of_le_of_lt i.isLt hk)) h
    · exact hz (by simpa using (ZMod.natCast_eq_zero_iff z.val p).mpr h)
  · rw [Nat.add_mul _ _ p, one_mul]
    exact Nat.lt_div_mul_add (NeZero.pos p)

/-- Lemma 2.5. The index set may label an arbitrary multiset of residues. -/
theorem sum_ne_zero_of_strips {ι : Type*} (hk : k < p) (I : Finset ι)
    (hI : I.Nonempty) (hc : I.card ≤ k) (z : ι → ZMod p)
    (hz : ∀ i ∈ I, z i ≠ 0) {b : Fin k → Fin k}
    (hb : ∀ i ∈ I, strips k (z i) = b) :
    ∑ i ∈ I, z i ≠ 0 := by
  let j : Fin k := ⟨I.card - 1, by have := card_pos.mpr hI; omega⟩
  have he : j.val + 1 = I.card := Nat.sub_add_cancel (card_pos.mpr hI)
  have h (i) (hi : i ∈ I) :
      (b j).val * p < I.card * (z i).val ∧
        I.card * (z i).val < ((b j).val + 1) * p := by
    simpa only [he, hb i hi] using strip_bounds hk _ (hz i hi) j
  have lower := sum_lt_sum_of_nonempty hI (fun i hi => (h i hi).1)
  have upper := sum_lt_sum_of_nonempty hI (fun i hi => (h i hi).2)
  simp only [sum_const, smul_eq_mul, ← mul_sum] at lower upper
  have h₁ := Nat.lt_of_mul_lt_mul_left lower
  have h₂ := Nat.lt_of_mul_lt_mul_left upper
  intro hzero
  have hd : p ∣ ∑ i ∈ I, (z i).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using hzero
  obtain ⟨m, hm⟩ := hd
  rw [hm, mul_comm p m] at h₁ h₂
  have := Nat.lt_of_mul_lt_mul_right h₁
  have := Nat.lt_of_mul_lt_mul_right h₂
  omega

end BeyondBox
