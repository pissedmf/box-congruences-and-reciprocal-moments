module

public import BeyondBox.Adaptive.Smoothing

/-!
# The complete movable part of a clean product
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

open PrimeSum Buckets
open scoped ContDiff

namespace Slice

variable (l : Slice ε J)

def part (w : ℕ) := radical (l.movable ∩ w.primeFactors)

theorem support (w : ℕ) :
    (l.part w).primeFactors = l.movable ∩ w.primeFactors :=
  Nat.primeFactors_prod fun _ h => (mem_segment.mp (mem_inter.mp h).1).1

theorem whole (w : ℕ) : l.part w ∣ w :=
  (prod_dvd_prod_of_subset (l.movable ∩ w.primeFactors) _ (fun p => p) inter_subset_right).trans w.prod_primeFactors_dvd

theorem simple (w : ℕ) : Squarefree (l.part w) := by
  have h := Nat.squarefree_prod_primeFactors (l.part w)
  rwa [l.support] at h

def clean (w : ℕ) := ∀ p ∈ l.movable, ¬ p^2 ∣ w

variable {l} in
theorem clean.avoids (h : l.clean w) (hw : w ≠ 0) : ∀ p ∈ l.movable, ¬p ∣ w / l.part w := by
  intro p hp hd
  have he := (Nat.dvd_div_iff_mul_dvd (l.whole w)).mp hd
  have hs : p ∈ (l.part w).primeFactors := by
    rw [l.support]
    exact mem_inter.mpr ⟨hp,Nat.mem_primeFactors.mpr
      ⟨(mem_segment.mp hp).1,dvd_of_mul_left_dvd he,hw⟩⟩
  apply h p hp
  rw [sq]
  exact (mul_dvd_mul (Nat.dvd_of_mem_primeFactors hs) (dvd_refl _)).trans he

variable {l} in
theorem clean.coprime (h : l.clean w) (hw : w ≠ 0) : (l.part w).Coprime (w / l.part w) := by
  refine Nat.coprime_of_dvd' fun p hp hd he => ?_
  have hs := Nat.mem_primeFactors.mpr ⟨hp,hd,(l.simple w).ne_zero⟩
  rw [l.support] at hs
  exact (h.avoids hw _ (mem_inter.mp hs).1 he).elim


theorem length (hw : 0 < w) (h : (w.divisors.card:ℝ) ≤ exp (20*J)) :
    ((l.part w).primeFactors.card:ℝ) ≤ 40*J := by
  rw [l.support]
  exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (bounded hw h)

theorem size (hw : 0 < w) (h : (w.divisors.card:ℝ) ≤ exp (20*J)) :
    log (l.part w) ≤ 40*J*exp (J-l.q) := by
  have hh : log (l.part w) = ∑ p ∈ (l.part w).primeFactors, log p := by
    have he := congrArg (fun k : ℕ => log k) (Nat.prod_primeFactors_of_squarefree (l.simple w))
    rw [Nat.cast_prod,log_prod (fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)] at he
    exact he.symm
  rw [hh]
  refine (sum_le_card_nsmul _ _ (exp (J-l.q)) ?_).trans ?_
  · intro p hp
    rw [l.support] at hp
    exact (l.high (mem_union_right _ (mem_inter.mp hp).1)).2.le
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (l.length hw h) (exp_pos _).le

end Slice

end Thin

end BeyondBox.Pairs
