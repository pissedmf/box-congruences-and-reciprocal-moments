module

public import BeyondBox.Limit.HeathBrown

/-!
# Odd denominators without restrictions on square factors
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open scoped Topology

open Arc

/-- Lift a modular inverse to the next period. This avoids any parity
requirement on the Dirichlet approximation. -/
theorem neighbour_data (r : ℚ) :
    ∃ (t : ℕ) (b : ℤ), r.den ≤ t ∧ t ≤ 2*r.den ∧ r.num*t-b*r.den = 1 := by
  have hp : 0 < (r.den:ℤ) := Int.natCast_pos.mpr r.den_pos
  obtain ⟨m,n,h⟩ := reduced r
  let x : ℤ := m % r.den + r.den
  have hx : (r.den:ℤ) ≤ x := le_add_of_nonneg_left (Int.emod_nonneg _ hp.ne')
  have hu : x < 2*r.den := by
    unfold x
    linarith [Int.emod_lt_of_pos m hp]
  have hv : (x.toNat:ℤ) = x := Int.toNat_of_nonneg (hp.le.trans hx)
  refine ⟨x.toNat,-(n+(m/r.den - 1)*r.num),?_,?_,?_⟩
  · omega
  · omega
  · rw [hv]
    unfold x
    linear_combination h + r.num * Int.emod_add_mul_ediv m (r.den:ℤ)

theorem neighbour (r : ℚ) :
    ∃ r' : ℚ, Odd r'.den ∧ r.den ≤ r'.den ∧ r'.den ≤ 2*r.den ∧
      |(r:ℝ)-r'| ≤ 1/(r.den:ℝ)^2 := by
  rcases Nat.even_or_odd r.den with he|ho
  · obtain ⟨t,b,hl,hu,h⟩ := neighbour_data r
    have ht := r.den_pos.trans_le hl
    have hc : IsCoprime b (t:ℤ) := ⟨-(r.den:ℤ),r.num,by linear_combination h⟩
    have hc' : b.natAbs.Coprime t := by
      rw [Int.isCoprime_iff_gcd_eq_one] at hc
      change b.natAbs.gcd (t:ℤ).natAbs = 1 at hc
      rw [Int.natAbs_natCast] at hc
      exact hc
    have ho : Odd t := by
      rcases Nat.even_or_odd t with ht|ht
      · obtain ⟨i,hi⟩ := he
        obtain ⟨j,hj⟩ := ht
        rw [hi,hj] at h
        push_cast at h
        have hm : 2*(r.num*j-b*i) = 1 := by linear_combination h
        omega
      exact ht
    refine ⟨⟨b,t,ht.ne',hc'⟩,ho,hl,hu,?_⟩
    have hp : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.den_pos
    have hh : (r.num:ℝ)*t-b*r.den = 1 := by exact_mod_cast h
    change |(r:ℝ) - ((⟨b,t,ht.ne',hc'⟩:ℚ):ℝ)| ≤ _
    rw [Rat.cast_def,Rat.cast_def]
    change |(r.num:ℝ)/r.den - (b:ℝ)/t| ≤ _
    have he : (r.num:ℝ)/r.den - (b:ℝ)/t = 1/((r.den:ℝ)*t) := by
      field_simp
      linarith only [hh]
    rw [he,abs_of_pos (by positivity), sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hp.le)
  · exact ⟨r,ho,le_rfl,by omega,by rw [sub_self,abs_zero]; positivity⟩

/-- A change of denominator by at most two costs at most a factor two
in the rational approximation error. -/
theorem odd_approximation {α P : ℝ} {r : ℚ} (hp : (r.den:ℝ) ≤ P)
    (ha : |α*r.den-r.num| ≤ 1/P) :
    ∃ r' : ℚ, Odd r'.den ∧ r.den ≤ r'.den ∧ r'.den ≤ 2*r.den ∧
      |α-r'| ≤ 2/(r.den:ℝ)^2 := by
  obtain ⟨r',ho,hl,hu,he⟩ := neighbour r
  have hq : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.den_pos
  have hh : |α-r| ≤ 1/(r.den:ℝ)^2 := by
    rw [Rat.cast_def,sub_div' hq.ne',abs_div,abs_of_pos hq,sq,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (ha.trans (one_div_le_one_div_of_le hq hp)) hq.le
  exact ⟨r',ho,hl,hu,(abs_sub_le α r r').trans ((add_le_add hh he).trans_eq (by ring))⟩

end BeyondBox.ModularMoment.Pair
