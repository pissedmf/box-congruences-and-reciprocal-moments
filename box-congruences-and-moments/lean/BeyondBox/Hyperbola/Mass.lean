module

public import BeyondBox.Hyperbola.Full

/-!
# Exact total gcd mass on a period and an upper bound on any prefix
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

def row (q u : ℕ) : ℝ := (q.gcd u:ℝ)/q

theorem row_nn (q u : ℕ) : 0 ≤ row q u := by unfold row; positivity

theorem gcd_sum (hq : 0 < q) (n : ℕ) :
    ∑ u ∈ segmentN n, (q.gcd u:ℝ) =
    ∑ d ∈ q.divisors, ((n/d:ℕ):ℝ)*d.totient := by
  have hh (u : ℕ) : (q.gcd u:ℝ) =
      ∑ d ∈ q.divisors, if d ∣ u then (d.totient:ℝ) else 0 := by
    have he : q.divisors.filter (fun d => d ∣ u) = (q.gcd u).divisors := by
      ext d
      simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hq.ne',(Nat.gcd_pos_of_pos_left u hq).ne']
    rw [← sum_filter,he,← Nat.cast_sum,Nat.sum_totient]
  simp only [hh]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,← multiple_count]
  rfl

theorem full_mass (hq : 0 < q) : ∑ u ∈ segmentN q, row q u = g q := by
  unfold row g
  rw [← sum_div,gcd_sum hq,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd),weight]
  field_simp

theorem prefix_mass (hq : 0 < q) (hx : 0 ≤ X) :
    ∑ u ∈ segmentN ⌊X⌋₊, row q u ≤ X/q*g q := by
  unfold row g
  rw [← sum_div,gcd_sum hq,sum_div,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hi := mul_le_mul_of_nonneg_right (cut hx (Nat.pos_of_mem_divisors hd)).1
    (Nat.cast_nonneg (α:=ℝ) d.totient)
  refine (div_le_div_of_nonneg_right hi (Nat.cast_nonneg q)).trans_eq ?_
  unfold weight
  ring

def G (q : ℕ) (h : ℤ) := ∑ u ∈ segmentN q,
  if (q.gcd u:ℤ) ∣ h then row q u else 0

theorem G_nn (q : ℕ) (h : ℤ) : 0 ≤ G q h := by
  exact sum_nonneg fun u _ => ite_nonneg (row_nn _ _) le_rfl

theorem G_le (hq : 0 < q) (h : ℤ) : G q h ≤ g q := by
  rw [← full_mass hq]
  exact sum_le_sum fun u _ => by split <;> first | exact le_rfl | exact row_nn _ _

theorem full (hq : 0 < q) (ha : IsCoprime a (q:ℤ)) (h : ℤ) :
    count a h q 0 q 0 q / q = G q h := by
  rw [count,box,domain,strip_zero,Nat.floor_natCast,← sum_boole,sum_product,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_boole,complete_row hq ha,Nat.cast_ite]
  split <;> simp [row]

end Hyperbola

end BeyondBox.Pairs
