module

public import BeyondBox.Endpoint.Legendre
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius expansion of a product divisibility condition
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

open ArithmeticFunction

def mu (b : ℕ) : ℝ := moebius b

theorem mu_le (b : ℕ) : |mu b| ≤ 1 := by
  unfold mu
  exact_mod_cast abs_moebius_le_one (n:=b)

theorem mu_sum (n : ℕ) :
    ∑ b ∈ n.divisors, mu b = if n = 1 then 1 else 0 := by
  simp only [mu,← Int.cast_sum,← coe_zeta_mul_apply,coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply]
  split <;> simp

theorem select (hd : 0 < d) (hj : j ∣ d) (u : ℕ) :
    (∑ b ∈ (d/j).divisors, if j*b ∣ u then mu b else 0) =
      if j = d.gcd u then 1 else 0 := by
  have hp := Nat.pos_of_dvd_of_pos hj hd
  have hr := Nat.div_pos (Nat.le_of_dvd hd hj) hp
  rw [← sum_filter]
  by_cases hu : j ∣ u
  · have hf : (d/j).divisors.filter (fun b => j*b ∣ u) = ((d/j).gcd (u/j)).divisors := by
      ext b
      simp [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,Nat.dvd_div_iff_mul_dvd hu,
        hr.ne',(Nat.gcd_pos_of_pos_left _ hr).ne']
    have hg : d.gcd u = j * (d/j).gcd (u/j) := by
      rw [← Nat.gcd_mul_left,Nat.mul_div_cancel' hj,Nat.mul_div_cancel' hu]
    rw [hf,mu_sum,hg]
    simp [show ∀ n : ℕ, j = j*n ↔ n = 1 from fun n => by
      constructor
      · intro h
        exact Nat.mul_left_cancel hp (h.symm.trans (mul_one _).symm)
      · rintro rfl
        simp]
  have hf : (d/j).divisors.filter (fun b => j*b ∣ u) = ∅ :=
    filter_eq_empty_iff.mpr fun b _ h => hu ((dvd_mul_right j b).trans h)
  have he : j ≠ d.gcd u := fun h => hu (h.symm ▸ Nat.gcd_dvd_right d u)
  rw [hf,sum_empty,ite_eq_right he]

def inPart (d j b : ℕ) (p : ℕ × ℕ) := j*b ∣ p.1 ∧ d/j ∣ p.2

theorem partition (hd : 0 < d) (h : d ∣ u*v) :
    (∑ j ∈ d.divisors, ∑ b ∈ (d/j).divisors,
      if inPart d j b (u,v) then mu b else 0) = 1 := by
  have hp := Nat.gcd_pos_of_pos_left u hd
  have h₁ := Nat.gcd_dvd_left d u
  have h₂ := Nat.gcd_dvd_right d u
  have hv : d/d.gcd u ∣ v := by
    refine (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left ?_
    rw [Nat.div_dvd_iff_dvd_mul h₁ hp,← mul_assoc,Nat.mul_div_cancel' h₂]
    exact h
  rw [sum_eq_single (d.gcd u)]
  · simpa [inPart,hv] using select hd h₁ u
  · intro j hj hn
    by_cases he : d/j ∣ v
    · simpa [inPart,he,hn] using select hd (Nat.dvd_of_mem_divisors hj) u
    simp [inPart,he]
  · exact fun hn => (hn (Nat.mem_divisors.mpr ⟨h₁,hd.ne'⟩)).elim

end Hyperbola

end BeyondBox.Pairs
