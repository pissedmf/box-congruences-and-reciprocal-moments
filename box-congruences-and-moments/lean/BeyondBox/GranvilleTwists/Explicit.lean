module

public import BeyondBox.GranvilleTwists.Coefficient
public import BeyondBox.GranvilleCount.Sigma

/-!
# The explicit sum of local products and pointwise decay of its summand
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.GranvilleTwists

def factorProduct (A : Nat.Primes → ℕ → ℝ) (q : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (A p (q.factorization p) - A p (q.factorization p + 1))

/-- The local expression in the synthesis. The zero index has zero
weight since the exponent is positive. -/
def explicitCoefficient (G : Type*) (j n : ℕ) (e V : ℝ) (A : Nat.Primes → ℕ → ℝ) :=
  V/(e*(Nat.card G:ℝ)) * ∑' q : ℕ, (q:ℝ)^(2*(j:ℝ)/n)*factorProduct A q

variable {X : Type*} {j n : ℕ} {L : Family X n j} {e V : ℝ}
    {A : Nat.Primes → ℕ → ℝ}

theorem FullInput.product_eq (J : FullInput L e V)
    (hA : ∀ p : Nat.Primes, ∀ h, J.localProb p h = A p h) {m : ℕ} (hm : 0 < m) :
    factorProduct A m = sigma J.rho m := by
  have hp := J.probability.sigma_product J.mass_pos J.product hm
  rw [factorProduct]
  exact (hp.congr_fun (fun p ↦ by rw [hA,hA])).tprod_eq

theorem FullInput.explicit (J : FullInput L e V) (G : Type*)
    (hA : ∀ p : Nat.Primes, ∀ h, J.localProb p h = A p h) :
    coefficient G j n e V J.rho = explicitCoefficient G j n e V A := by
  rw [coefficient,explicitCoefficient,series,exponent]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with h | h
  · have hj := L.pos
    have hn : 0 < n := (Nat.zero_le _).trans_lt L.gap
    have hw : 0 < 2*(j:ℝ)/n := by positivity
    rw [h,Nat.cast_zero,Real.zero_rpow hw.ne',zero_mul,zero_mul]
  rw [J.product_eq hA h]

theorem FullInput.sigma_le (J : FullInput L e V) {m : ℕ} (hm : 0 < m) :
    sigma J.rho m ≤ J.rho m 1 := by
  have ht := normalized_product J.probability.positive J.product hm.ne'
  have hs := J.probability.sigma_product J.mass_pos J.product hm
  change sigma J.rho m ≤ J.mass * normalized J.localProb (m*1)
  rw [mul_one]
  refine le_of_tendsto_of_tendsto' hs ht fun s ↦ prod_le_prod₀ ?_ ?_
  · exact fun p _ ↦ sub_nonneg.mpr (J.probability.anti p p.property (Nat.le_succ _))
  exact fun p _ ↦ sub_le_self _ (J.probability.nonneg p p.property _)

theorem FullInput.summand_bound (J : FullInput L e V)
    (hA : ∀ p : Nat.Primes, ∀ h, J.localProb p h = A p h) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      |(m:ℝ)^(2*(j:ℝ)/n) * factorProduct A m| ≤
        C * (m:ℝ)^(2*(j:ℝ)/n - 2 + ε) := by
  obtain ⟨C,hC,h⟩ := (J.probability.density J.mass_pos).decay ε hε
  refine ⟨C,hC,fun m hm ↦ ?_⟩
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : 0 ≤ sigma J.rho m :=
    J.probability.sigma_nonneg J.mass_pos J.product hm
  have hu : J.rho m 1 ≤ C * (m:ℝ)^(-2+ε) := by
    simpa only [mul_one,rho] using h m 1 (by simpa using hm)
  rw [J.product_eq hA hm,abs_of_nonneg (mul_nonneg (by positivity) hs)]
  refine (mul_le_mul_of_nonneg_left ((J.sigma_le hm).trans hu) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hp]
  congr 2
  ring

end BeyondBox.GranvilleTwists
