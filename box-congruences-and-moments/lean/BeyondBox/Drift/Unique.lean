module

public import BeyondBox.Drift.Heavy

/-!
# Only one residue with large common divisor in a short interval
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

def labels (t T L : ℝ) := integers (t-T) (t+L)

theorem labels_bound (hz : 1 ≤ Z) (ht : 0 ≤ T) (hl : 0 ≤ L)
    (hs : T+L ≤ Z^3) (t : ℝ) :
    ((labels t T L).card:ℝ) ≤ 2*Z^3 := by
  have hu := upper_count (by linarith : t-T ≤ t+L)
  unfold labels
  linarith [one_le_pow₀ hz (n:=3)]

theorem common_gap (r : Range Z C q) (hh : Z^110 < (common h q:ℝ))
    (hk : Z^110 < (common k q:ℝ)) :
    Z^18 < ((common h q).gcd (common k q):ℝ) := by
  let d := common h q
  let e := common k q
  have hz := zero_lt_one.trans_le r.one
  have hl : (d.lcm e:ℝ) ≤ Z^202 := by
    exact (Nat.cast_le.mpr (Nat.le_of_dvd r.pos
      (Nat.lcm_dvd (right_dvd h q) (right_dvd k q)))).trans r.hi
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ Z^202 by positivity)
  rw [← pow_add,show 18+202 = 110+110 by rfl,pow_add]
  refine (mul_lt_mul_of_pos_left hk (by positivity : 0 < Z^110)).trans_le ?_
  have hi : (d:ℝ)*e = (d.gcd e:ℝ)*d.lcm e := by exact_mod_cast (Nat.gcd_mul_lcm d e).symm
  exact le_trans (mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg _))
    (hi.le.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)))

theorem lone (r : Range Z C q) (hs : T+L ≤ Z^3) (t : ℝ) :
    ((labels t T L).filter fun h => ¬ (common h q:ℝ) ≤ Z^110).card ≤ 1 := by
  rw [card_le_one]
  intro h hh k hk
  obtain ⟨hh,he⟩ := mem_filter.mp hh
  obtain ⟨hk,ke⟩ := mem_filter.mp hk
  have hi := common_gap r (lt_of_not_ge he) (lt_of_not_ge ke)
  obtain ⟨hh,hj⟩ := mem_integers.mp hh
  obtain ⟨hk,hl⟩ := mem_integers.mp hk
  let d := (common h q).gcd (common k q)
  have hd : (d:ℤ) ∣ h-k := by
    apply dvd_sub
    · exact dvd_trans (by exact_mod_cast Nat.gcd_dvd_left (common h q) (common k q) :
        (d:ℤ) ∣ common h q) (left_dvd h q)
    exact dvd_trans (by exact_mod_cast Nat.gcd_dvd_right (common h q) (common k q) :
      (d:ℤ) ∣ common k q) (left_dvd k q)
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have hu := hs.trans (pow_le_pow_right₀ r.one (show 3 ≤ (18:ℕ) by decide))
  have hn : |(h:ℝ)-k| < d := by rw [abs_lt]; constructor <;> linarith
  have hb : |h-k| < (d:ℤ) := by exact_mod_cast hn
  rw [← Int.natCast_natAbs,Int.ofNat_lt] at hb
  exact hb

end Drift

end BeyondBox.Pairs
