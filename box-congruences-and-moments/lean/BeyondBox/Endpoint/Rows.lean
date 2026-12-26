module

public import BeyondBox.Endpoint.Interior

/-!
# The totient mass visible on a fixed row
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

def collection (q M : ℕ) := ((segmentN M) ×ˢ (segmentN M)).filter (fun v => q ∣ v.1*v.2)

def piece (q M u : ℕ) := (middle q M).filter (fun d => d ∣ u)

theorem piece_bound (hq : 0 < q) (M u : ℕ) :
    (∑ d ∈ piece q M u, (d.totient:ℝ)) ≤ q.gcd u := by
  have hi : piece q M u ⊆ (q.gcd u).divisors := by
    intro d hd
    obtain ⟨hd,hu⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hu,
      (Nat.gcd_pos_of_pos_left u hq).ne'⟩
  rw [← Nat.cast_sum,Nat.cast_le]
  exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => Nat.zero_le _)).trans_eq (Nat.sum_totient _)

theorem divider (hq : 0 < q) (h : (piece q M u).Nonempty) : q/q.gcd u ≤ M := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨hd,hu⟩ := mem_filter.mp hd
  obtain ⟨hd,_,hm⟩ := mem_filter.mp hd
  exact (Nat.div_le_div_left
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left u hq) (Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) hu))
    (Nat.pos_of_mem_divisors hd)).trans hm

theorem contained (hq : 0 < q) (M u : ℕ) :
    Sieve.multiples (segmentN M) (q/q.gcd u) ⊆ (segmentN M).filter (fun v => q ∣ u*v) := by
  intro v hv
  obtain ⟨hv,hd⟩ := mem_filter.mp hv
  have he := (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left q u)
    (Nat.gcd_pos_of_pos_left u hq)).mp hd
  exact mem_filter.mpr ⟨hv,he.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right q u) _)⟩

theorem slice (hq : 0 < q) (M u : ℕ) :
    M * (∑ d ∈ piece q M u, (d.totient:ℝ)) ≤
    2*((segmentN M).filter (fun v => q ∣ u*v)).card*(q:ℝ) := by
  rcases (piece q M u).eq_empty_or_nonempty with hh|hh
  · rw [hh,sum_empty,mul_zero]; positivity
  have hd := Nat.gcd_dvd_left q u
  have hp := Nat.gcd_pos_of_pos_left u hq
  have hm := lower_div (divider hq hh) (Nat.div_pos (Nat.le_of_dvd hq hd) hp)
  have he := card_le_card (contained hq M u)
  rw [multiple_count] at he
  refine (mul_le_mul_of_nonneg_left (piece_bound hq M u) (Nat.cast_nonneg M)).trans ?_
  refine (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc (2*_),← Nat.cast_mul,Nat.div_mul_cancel hd]
  gcongr

end Endpoint

end BeyondBox.Pairs
