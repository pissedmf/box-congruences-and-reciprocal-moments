module

public import BeyondBox.SparseSieve.LinearSieve

/-!
# Summing the sieve errors for marked prime divisors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

variable {ι : Type}

theorem remainder_nonneg (s : Finset ι) (Q : ι → ℕ) (Y : ℝ) (d : ℕ) :
    0 ≤ remainder s Q Y d := abs_nonneg _

theorem cost_nonneg (s : Finset ι) (Q : ι → ℕ) (Y D : ℝ) (p : ℕ) :
    0 ≤ cost s Q Y D p := sum_nonneg (fun _ _ => abs_nonneg _)

theorem remainder_marked (s : Finset ι) (Q : ι → ℕ) (Y : ℝ)
    {p d : ℕ} (h : p.Coprime d) :
    remainder (s.filter fun i => p ∣ Q i) Q (Y / p) d = remainder s Q Y (p*d) := by
  have he : (s.filter fun i => p ∣ Q i).filter (fun i => d ∣ Q i) =
      s.filter (fun i => p*d ∣ Q i) := by
    ext i
    rw [filter_filter, mem_filter, mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun ⟨h₁,h₂⟩ => h.mul_dvd_of_dvd_of_dvd h₁ h₂,
       fun hd => ⟨dvd_trans (dvd_mul_right _ _) hd, dvd_trans (dvd_mul_left _ _) hd⟩⟩
  rw [remainder, remainder, he, Nat.cast_mul, ← div_mul_eq_div_div]

theorem cost_marked_le (s : Finset ι) (Q : ι → ℕ) (Y : ℝ)
    {D : ℝ} (hD : 0 ≤ D) {p : ℕ} (hp : 0 < p) :
    cost (s.filter fun i => p ∣ Q i) Q (Y / p) (D / p) p ≤
      ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d => p ∣ d), remainder s Q Y d := by
  let l := (Icc 1 ⌊D / p⌋₊).filter (Nat.Coprime p)
  have hsub : l.image (p * ·) ⊆ (Icc 1 ⌊D⌋₊).filter (fun d => p ∣ d) := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp (mem_filter.mp hm).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hm₁,Nat.le_floor ?_⟩,dvd_mul_right _ _⟩
    have hle := (Nat.cast_le.mpr hm₂ : (m:ℝ) ≤ ⌊D / p⌋₊).trans
      (Nat.floor_le (div_nonneg hD (Nat.cast_nonneg _)))
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (p:ℝ))).mp hle
  have hinj : Set.InjOn (p * ·) (l : Set ℕ) := fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl fun _ hd => remainder_marked s Q Y (mem_filter.mp hd).2)

/-- A remainder has one occurrence at most for each distinct marked divisor.
No primality assumption is needed. -/
theorem sum_marked_cost (s : Finset ι) (Q : ι → ℕ) (Y : ℝ)
    {D B : ℝ} (hD : 0 ≤ D) (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p)
    (hm : ∀ n ∈ Icc 1 ⌊D⌋₊, ((P.filter fun p => p ∣ n).card : ℝ) ≤ B) :
    (∑ p ∈ P, cost (s.filter fun i => p ∣ Q i) Q (Y / p) (D / p) p) ≤
      B * cost s Q Y D 1 := by
  refine le_trans (sum_le_sum fun p h => cost_marked_le s Q Y hD (hp p h)) ?_
  simp_rw [sum_filter]
  rw [sum_comm, cost_one, mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm n hn) (remainder_nonneg _ _ _ _)

end BeyondBox.SparseSieve
