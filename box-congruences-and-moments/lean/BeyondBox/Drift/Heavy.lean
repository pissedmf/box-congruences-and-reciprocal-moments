module

public import BeyondBox.Drift.Spacing

/-!
# Rows with large gcd are rare, and every exceptional solution has such a coordinate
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

theorem product_dvd (hd : 0 < d) (hdq : d ∣ q) (hp : d ∣ u*v) :
    d ∣ q.gcd u * q.gcd v := by
  have hi := Nat.gcd_pos_of_pos_left u hd
  have h₁ := Nat.gcd_dvd_left d u
  have h₂ := Nat.gcd_dvd_right d u
  have hv : d/d.gcd u ∣ v := by
    refine (Nat.coprime_div_gcd_div_gcd hi).dvd_of_dvd_mul_left ?_
    rw [Nat.div_dvd_iff_dvd_mul h₁ hi,← mul_assoc,Nat.mul_div_cancel' h₂]
    exact hp
  have he := Nat.mul_dvd_mul (Nat.dvd_gcd (h₁.trans hdq) h₂)
    (Nat.dvd_gcd ((Nat.div_dvd_of_dvd h₁).trans hdq) hv)
  rwa [Nat.mul_div_cancel' h₁] at he

theorem heavy (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (he : Z^110 < (common h q:ℝ)) (hp : congr a h q (u,v)) :
    Z^55 < (q.gcd u:ℝ) ∨ Z^55 < (q.gcd v:ℝ) := by
  by_contra! hl
  have hd := product_dvd (common_pos h hq) (right_dvd h q) (divides ha hp)
  have hh := Nat.le_of_dvd (mul_pos (Nat.gcd_pos_of_pos_left _ hq)
    (Nat.gcd_pos_of_pos_left _ hq)) hd
  have hi : (common h q:ℝ) ≤ (q.gcd u:ℝ)*q.gcd v := by exact_mod_cast hh
  exact he.not_ge (hi.trans ((mul_le_mul hl.1 hl.2 (Nat.cast_nonneg _)
    (le_trans (Nat.cast_nonneg _) hl.1)).trans_eq (pow_add Z 55 55).symm))

def largeRows (q : ℕ) (Z X : ℝ) :=
  (segmentN ⌊X⌋₊).filter fun u => Z^55 < (q.gcd u:ℝ)

theorem rare (r : Range Z C q) (hx : 0 ≤ X) :
    ((largeRows q Z X).card:ℝ) ≤ X/Z^54 := by
  let s := q.divisors.filter (fun d : ℕ => Z^55 < (d:ℝ))
  let f := fun d => Sieve.multiples (segmentN ⌊X⌋₊) d
  have hs : largeRows q Z X ⊆ s.biUnion f := by
    intro u hu
    obtain ⟨hi,hj⟩ := mem_filter.mp hu
    refine mem_biUnion.mpr ⟨q.gcd u,?_,mem_filter.mpr ⟨hi,Nat.gcd_dvd_right q u⟩⟩
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,r.pos.ne'⟩,hj⟩
  have hz := zero_lt_one.trans_le r.one
  have he (d) (hd : d ∈ s) : ((f d).card:ℝ) ≤ X/Z^55 := by
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    rw [show (f d).card = ⌊X⌋₊/d from multiple_count _ _]
    exact (cut hx (Nat.pos_of_mem_divisors hd)).1.trans
      (div_le_div_of_nonneg_left hx (by positivity) hl.le)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  refine hh.trans ((sum_le_card_nsmul _ _ _ he).trans ?_)
  rw [nsmul_eq_mul]
  have hc := (Nat.cast_le.mpr (show s.card ≤ q.divisors.card from card_filter_le _ _)).trans r.tau
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ X/Z^55)).trans_eq ?_
  field_simp

end Drift

end BeyondBox.Pairs
