module

public import BeyondBox.Specialization.Factorials

/-!
# An elementary good-prime criterion with an arbitrary exceptional set

The strict inequality pays separately for the small primes and the
large excluded primes. A prime divisor outside both sets yields a root
of the given polynomial in the required interval.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {Y L U V : ℕ} {f : ℤ[X]}

def cost (d Y L U T : ℕ) :=
  (d : ℝ) * (((Y : ℝ) + T) * Real.log U +
    2*(4 * L * Real.log Y + (T : ℝ) * (L * Real.log U) / Y))

theorem total_mass (hf : f.Monic) (r : ℤ) (hu : U ≠ 0)
    (hs : ∀ i ∈ range L, sample f r i ≤ U) (S : Finset ℕ) :
    ∑ p ∈ S, logMass f r L p ≤
      f.natDegree * (S.card * Real.log U + 2 * ∑ p ∈ S, weight p L.factorial) := by
  refine (sum_le_sum (fun p (_ : p ∈ S) => local_bound hf r hu hs p)).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

theorem criterion (hf : f.Monic) (r : ℤ) (T : Finset ℕ)
    (hy : 0 < Y) (hu : 0 < U) (hv : 0 < V)
    (hs : ∀ i ∈ range L, V ≤ sample f r i ∧ sample f r i ≤ U)
    (hc : cost f.natDegree Y L U T.card < L * Real.log V) :
    ∃ p : ℕ, p.Prime ∧ Y < p ∧ p ≤ U ∧ p ∉ T ∧ ∃ i ∈ range L, p ∣ sample f r i := by
  by_contra! h
  let S := Icc 1 Y
  let B := T.filter fun p => Y < p ∧ p ≤ U
  have hdis : Disjoint S B := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_filter.mp h₂).2.1.not_ge (mem_Icc.mp h₁).2
  have hu' := fun i hi => (hs i hi).2
  have hle (i) (hi : i ∈ range L) : Real.log V ≤ ∑ p ∈ S ∪ B, weight p (sample f r i) := by
    have hn := hv.trans_le (hs i hi).1
    have hq : (sample f r i).primeFactors ⊆ S ∪ B := by
      intro p hp
      obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
      have he := (Nat.le_of_dvd hn hd).trans (hu' i hi)
      rw [mem_union]
      rcases le_or_gt p Y with h₁|h₁
      · exact Or.inl (mem_Icc.mpr ⟨hp'.pos,h₁⟩)
      have ht : p ∈ T := by
        by_contra hh
        exact h p hp' h₁ he hh i hi hd
      exact Or.inr (mem_filter.mpr ⟨ht,h₁,he⟩)
    rw [← log_cover hn.ne' hq]
    exact Real.log_le_log (Nat.cast_pos.mpr hv) (Nat.cast_le.mpr (hs i hi).1)
  have hn := sum_le_sum hle
  rw [sum_const, nsmul_eq_mul, card_range, sum_comm] at hn
  apply hc.not_ge
  refine hn.trans ((total_mass hf r hu.ne' hu' (S ∪ B)).trans ?_)
  have hb : (B.card : ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hl := large_sum B (fun p hp => (show Y < p ∧ p ≤ U from (mem_filter.mp hp).2)) L
  have hl' : ∑ p ∈ B, weight p L.factorial ≤ (T.card : ℝ) * (L * Real.log U) / Y := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hl.trans (mul_le_mul_of_nonneg_right hb (mul_nonneg (Nat.cast_nonneg _) (log_nn _)))
  have hS : S.card = Y := by simp [S]
  rw [sum_union hdis, card_union_of_disjoint hdis, hS, Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add_right hb _) (log_nn U))
    (mul_le_mul_of_nonneg_left
      (add_le_add (small_sum S (fun _ hp => (mem_Icc.mp hp).2) L) hl') (by norm_num)))
        (Nat.cast_nonneg _)

end BeyondBox.Specialization
