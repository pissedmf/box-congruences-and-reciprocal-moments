module

public import BeyondBox.Sieve.Error

/-!
# Sieving the quotient even at primes already dividing the prescribed factor
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

namespace Sieve

variable {S W t : Finset ℕ} {w m k : ℕ} {A E : ℝ}

def multiples (W : Finset ℕ) (d : ℕ) := W.filter fun w => d ∣ w

def avoid (W S : Finset ℕ) (m : ℕ) :=
  (multiples W m).filter fun w => ∀ p ∈ S, ¬p ∣ w / m

def hit (w p : ℕ) : ℝ := if p ∣ w then 1 else 0

def radical (t : Finset ℕ) := ∏ p ∈ t, p

theorem all_dvd (h : ∀ p ∈ t, Nat.Prime p) :
    (∀ p ∈ t, p ∣ w) ↔ radical t ∣ w := by
  refine ⟨fun hh => ?_,fun hw p hp => (dvd_prod_of_mem (fun p => p) hp).trans hw⟩
  by_cases hw : w = 0
  · rw [hw]; exact dvd_zero _
  have he : (radical t).primeFactors = t := Nat.primeFactors_prod h
  have hs : (radical t).primeFactors ⊆ w.primeFactors := by
    rw [he]
    exact fun p hp => Nat.mem_primeFactors.mpr ⟨h p hp,hh p hp,hw⟩
  have hd := (Nat.prod_primeFactors_dvd_iff hw).mpr hs
  rwa [he] at hd

theorem signs (f : ℕ → ℝ) (t : Finset ℕ) :
    ∏ p ∈ t, -f p = (-1:ℝ)^t.card * ∏ p ∈ t, f p := by
  rw [← prod_const,← prod_mul_distrib]
  simp

theorem coefficient (h : ∀ p ∈ t, Nat.Prime p) (w : ℕ) :
    ∏ p ∈ t, -hit w p = (-1:ℝ)^t.card * if radical t ∣ w then 1 else 0 := by
  rw [signs]
  simp only [hit,prod_boole,all_dvd h]

theorem avoid_le (W S : Finset ℕ) (m : ℕ) (hk : Even k) :
    ((avoid W S m).card:ℝ) ≤ ∑ w ∈ multiples W m, first S (hit (w/m)) k := by
  rw [avoid,← sum_boole]
  apply sum_le_sum
  intro w _
  have hi (p) (_ : p ∈ S) : hit (w/m) p ∈ Set.Icc (0:ℝ) 1 := by
    unfold hit; split <;> simp
  refine le_trans ?_ (upper hi hk)
  have he (p) : 1 - hit (w/m) p = if ¬ p ∣ w/m then (1:ℝ) else 0 := by
    by_cases h : p ∣ w/m <;> simp [hit,h]
  simp only [he,prod_boole]
  split <;> simp_all

theorem together (W : Finset ℕ) (m : ℕ) (t : Finset ℕ) :
    (multiples W m).filter (fun w => radical t ∣ w / m) = multiples W (m * radical t) := by
  ext w
  simp only [multiples,mem_filter]
  exact ⟨fun h => ⟨h.1.1,(Nat.dvd_div_iff_mul_dvd h.1.2).mp h.2⟩,
    fun h => by
      have hm := dvd_of_mul_right_dvd h.2
      exact ⟨⟨h.1,hm⟩,(Nat.dvd_div_iff_mul_dvd hm).mpr h.2⟩⟩

theorem filtered (W : Finset ℕ) (m : ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (hk : Even k) :
    ((avoid W S m).card:ℝ) ≤ ∑ t ∈ subsets S k,
      (-1:ℝ)^t.card * (multiples W (m * radical t)).card := by
  refine (avoid_le W S m hk).trans_eq ?_
  unfold first
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have h (p) (hpt : p ∈ t) := hp p (mem_powerset.mp (mem_filter.mp ht).1 hpt)
  simp only [coefficient h,← mul_sum,sum_boole,together]

end Sieve

end BeyondBox.Pairs
