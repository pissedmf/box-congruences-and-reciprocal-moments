module

public import BeyondBox.Specialization.Monic

/-!
# Logarithmic bookkeeping over a finite set of primes
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {p n L U : ℕ} {f : ℤ[X]}

def weight (p n : ℕ) : ℝ := (n.factorization p : ℝ) * Real.log p

theorem log_nn (p : ℕ) : 0 ≤ Real.log p := by
  rcases p.eq_zero_or_pos with h|h
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast h)

theorem weight_nn (p n : ℕ) : 0 ≤ weight p n := mul_nonneg (Nat.cast_nonneg _) (log_nn p)

theorem weight_miss (n p : ℕ) (h : p ∉ n.primeFactors) : weight p n = 0 := by
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
  simp [weight,h]

theorem log_sum (hn : n ≠ 0) : Real.log n = ∑ p ∈ n.primeFactors, weight p n := by
  have h : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  conv_lhs => rw [h]
  rw [Real.log_prod]
  · simp [weight,Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)

theorem log_cover (hn : n ≠ 0) {S : Finset ℕ} (h : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, weight p n :=
  (log_sum hn).trans (sum_subset h fun _ _ hp => weight_miss _ _ hp)

theorem log_upper (hn : n ≠ 0) (S : Finset ℕ) : ∑ p ∈ S, weight p n ≤ Real.log n := by
  rw [log_cover hn (subset_union_right (s₁ := S))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ => weight_nn p _

def sample (f : ℤ[X]) (r : ℤ) (i : ℕ) := (f.eval (r+i)).natAbs

def logMass (f : ℤ[X]) (r : ℤ) (L p : ℕ) := ∑ i ∈ range L, weight p (sample f r i)

theorem local_bound (hf : f.Monic) (r : ℤ) (hu : U ≠ 0)
    (hs : ∀ i ∈ range L, sample f r i ≤ U) (p : ℕ) :
    logMass f r L p ≤ f.natDegree * (Real.log U + 2 * weight p L.factorial) := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    let w (i : ℕ) := padicValInt p (f.eval (r+i))
    have hw (i) (hi : i ∈ range L) : w i ≤ Nat.log p U :=
      (multiplicity_le_nat_log (sample f r i)).trans (Nat.log_mono_right (hs i hi))
    have h := multiplicities hf rfl r (range L) Subset.rfl w hw
      (fun i _ => padicValInt_dvd (p := p) _)
    have h₁ : ((∑ i ∈ range L, w i : ℕ) : ℝ) ≤
        (f.natDegree : ℝ) * ((Nat.log p U : ℝ) + 2 * (multiplicity p L.factorial : ℝ)) := by
      exact_mod_cast h
    have h₂ := Real.log_le_log
      (pow_pos (Nat.cast_pos (α := ℝ) |>.mpr hp.pos) (Nat.log p U))
      (show (p : ℝ) ^ Nat.log p U ≤ (U : ℝ) by exact_mod_cast Nat.pow_log_le_self p hu)
    rw [Real.log_pow] at h₂
    have he : logMass f r L p = ((∑ i ∈ range L, w i : ℕ) : ℝ) * Real.log p := by
      simp only [logMass,weight, Nat.factorization_def _ hp,Nat.cast_sum,sum_mul,w,padicValInt,sample]
    rw [he,weight,Nat.factorization_def _ hp]
    refine (mul_le_mul_of_nonneg_right h₁ (log_nn p)).trans ?_
    rw [mul_assoc, add_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_left h₂ _) (Nat.cast_nonneg _)
  · have hh : logMass f r L p = 0 := by
      simp [logMass,weight,Nat.factorization_eq_zero_of_not_prime _ hp]
    rw [hh]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (log_nn _)
      (mul_nonneg (by norm_num) (weight_nn _ _)))

end BeyondBox.Specialization
