module

public import BeyondBox.RankStrata.Data
public import BeyondBox.GranvilleCount.Sigma

/-!
# Inversion over all multiples of a fixed square divisor
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankStrata


open scoped ArithmeticFunction.Moebius

variable {A : ℕ → ℕ → ℝ} {B : ℝ} {d : ℕ}

def summand (A : ℕ → ℕ → ℝ) (B : ℝ) (d : ℕ) (p : ℕ × ℕ) : ℝ :=
  (μ p.2 : ℝ) * law A B (d * p.1) p.2

theorem summable (hA : LocalLaw A) (hB : 0 < B) (hd : d ≠ 0) :
    Summable (summand A B d) := by
  have hi : Function.Injective (fun p : ℕ × ℕ => (d * p.1, p.2)) := by
    intro p q h
    exact Prod.ext (mul_left_cancel₀ hd (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hs := ((hA.density hB).summable_term le_rfl zero_lt_one).comp_injective hi
  unfold summand
  simpa only [Function.comp_def, term, Real.rpow_zero, one_mul] using hs

theorem product_fibre (A : ℕ → ℕ → ℝ) (B : ℝ) (d n : ℕ) :
    (∑' p : (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' ({n} : Set ℕ), summand A B d p) =
      if n = 1 then B * normalized A d else 0 := by
  rw [_root_.tsum_subtype]
  rw [tsum_eq_sum (s := n.divisorsAntidiagonal) (by
    intro p hp
    by_cases he : p.1*p.2 = n
    · have hn : n = 0 := by_contra fun hn => hp (Nat.mem_divisorsAntidiagonal.mpr ⟨he,hn⟩)
      simp [Set.indicator, summand, law, mul_assoc, he, hn]
    · simp [Set.indicator, he])]
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal, (μ p.2:ℝ) * (B * normalized A (d*n)) := by
      refine sum_congr rfl fun p hp => ?_
      have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
      simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, he, ite_true,
        summand, law, mul_assoc]
    _ = _ := by
      rw [← sum_mul, Nat.sum_divisorsAntidiagonal' (fun _ k => (μ k:ℝ)), sum_mu]
      split <;> simp_all

theorem shifted_total (hA : LocalLaw A) (hB : 0 < B) (hd : d ≠ 0) :
    HasSum (fun t => sigma (law A B) (d*t)) (B * normalized A d) := by
  have hs := (summable hA hB hd).hasSum
  have hh := hs.tsum_fiberwise (fun p : ℕ × ℕ => p.1*p.2)
  have he : HasSum (fun n : ℕ => if n = 1 then B * normalized A d else 0)
      (∑' p, summand A B d p) :=
    hh.congr_fun (fun n => (product_fibre A B d n).symm)
  have hv : (∑' p, summand A B d p) = B * normalized A d := by
    rw [← he.tsum_eq, tsum_ite_eq]
  rw [← hv]
  apply hs.prod_fiberwise
  intro t
  exact ((hA.density hB).summable_sigma (d*t)).hasSum

theorem multiples (hA : LocalLaw A) (hB : 0 < B) (hd : d ≠ 0) :
    HasSum (fun t => if d ∣ t then sigma (law A B) t else 0) (B * normalized A d) := by
  have hi : Function.Injective (fun t => d*t) := fun _ _ h => mul_left_cancel₀ hd h
  refine (hi.hasSum_iff ?_).mp ?_
  · intro x hx
    exact ite_eq_right (fun h => hx (by simpa [Set.mem_range, dvd_def, eq_comm] using h))
  · simpa only [Function.comp_def, dvd_mul_right, ite_true] using shifted_total hA hB hd

end BeyondBox.RankStrata
