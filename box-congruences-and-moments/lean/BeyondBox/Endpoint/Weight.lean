module

public import BeyondBox.Limit.Truelsen
public import Mathlib.Data.Finset.NatDivisors

/-!
# Divisor weights in the criterion at exponent three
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

def weight (d : ℕ) := (d.totient:ℝ) / d

def g (q : ℕ) := ∑ d ∈ q.divisors, weight d

def inverse (q : ℕ) := ∑ d ∈ q.divisors, (√(d:ℝ))⁻¹

theorem weight_nn (d : ℕ) : 0 ≤ weight d := by unfold weight; positivity

theorem wle (hd : 0 < d) : weight d ≤ 1 :=
  (div_le_one (by exact_mod_cast hd : (0:ℝ)<d)).mpr (by exact_mod_cast Nat.totient_le d)

theorem gnn (q : ℕ) : 0 ≤ g q := sum_nonneg fun _ _ => weight_nn _

theorem gle (q : ℕ) : g q ≤ q.divisors.card := by
  simpa [g] using sum_le_card_nsmul q.divisors weight 1
    (fun _ h => wle (Nat.pos_of_mem_divisors h))

theorem gone (hq : 0 < q) : 1 ≤ g q := by
  have hh := single_le_sum (f:=weight) (fun i _ => weight_nn i)
    (Nat.one_mem_divisors.mpr hq.ne')
  simpa [weight,g] using hh

theorem gmono (hq : 0 < q) (hd : d ∣ q) : g d ≤ g q :=
  sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hq.ne' hd)
    (fun i _ _ => weight_nn i)

theorem convolution {f : ℕ → ℝ} (hf : ∀ {u v : ℕ}, u.Coprime v → f (u*v) = f u * f v)
    (h : m.Coprime n) :
    ∑ d ∈ (m*n).divisors, f d =
      (∑ a ∈ m.divisors, f a) * (∑ b ∈ n.divisors, f b) := by
  rw [Nat.divisors_mul,Finset.mul_def, sum_image h.mul_injOn_divisors,sum_product,
    Finset.sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v hv => ?_
  exact hf ((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hu)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hv))

theorem gmul (h : m.Coprime n) : g (m*n) = g m * g n := by
  refine convolution (f:=weight) ?_ h
  intro u v hh
  rw [weight,weight,weight,Nat.totient_mul hh,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

theorem inv_mul (h : m.Coprime n) : inverse (m*n) = inverse m * inverse n := by
  refine convolution (f:=fun d => (√(d:ℝ))⁻¹) ?_ h
  intro u v _
  rw [Nat.cast_mul,sqrt_mul (by positivity),mul_inv]

end Endpoint

end BeyondBox.Pairs
