module

public import BeyondBox.MarkedComparison.Main

/-!
# Quantifier order of the two analytic inputs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

/-- The prime half of Hughes with A fixed before the number k+1 of slots.
Only one fixed nonzero shift is used. The lower cutoff exponent may be
rounded up to an integer by enlarging the threshold. -/
structure PrimeOffer (s : ℤ) (θ κ : ℝ) (A : ℕ) where
  k : ℕ
  B : ℕ
  C : ℝ
  constant : ℝ
  threshold : ℝ
  nonneg : 0 ≤ constant
  estimate : ∀ x ≥ threshold, Published (Option (Fin k)) s x θ κ C B
    (constant * x / (log x)^A) (Fintype.card (Option (Fin k)))

/-- Standard maximal Bombieri--Vinogradov in the theta formulation
restricted to any level at most the cube root of the dyadic length. -/
structure ProgressionOffer (A : ℕ) where
  constant : ℝ
  threshold : ℕ
  estimate : ∀ r ≥ threshold, ∀ N, N^3 ≤ r →
    Distribution r N (constant * r / (log r)^A)

def HughesInput (s : ℤ) : Prop :=
  ∀ θ κ : ℝ, 0 < θ → θ < 1/2 → 0 < κ → κ < min θ ((1-2*θ)/3) →
    ∀ A : ℕ, 0 < A → Nonempty (PrimeOffer s θ κ A)

def DistributionInput : Prop := ∀ A : ℕ, 0 < A → Nonempty (ProgressionOffer A)

theorem published_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℤ} {x θ κ C B E F : ℝ} {K : ℕ} (h : Published ι s x θ κ C B E K)
    (he : E ≤ F) : Published ι s x θ κ C B F K := by
  intro Y w H v r hK hr hH hC hk ht hw hw' hY ξ hξ
  exact (h Y w H v r hK hr hH hC hk ht hw hw' hY ξ hξ).trans he

theorem PrimeOffer.window {s : ℤ} {θ κ T x : ℝ} {p : ℕ} (H : PrimeOffer s θ κ (2*p+2))
    (hT : 2 ≤ T) (ht : H.threshold ≤ x) (hx : T ≤ log x)
    (hp : 0 < x) (hC : H.constant ≤ T) :
    Published (Option (Fin H.k)) s x θ κ H.C H.B
      (1 / (2 * (T^p)^2) * x) (Fintype.card (Option (Fin H.k))) := by
  have h : 0 < T := by linarith
  refine published_mono (H.estimate _ ht) ?_
  calc
    _ ≤ T * x / T^(2*p+2) := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hC hp.le) (by positivity) (pow_le_pow_left₀ h.le hx _)
    _ = 1 / (T * (T^p)^2) * x := by
      rw [pow_add,Nat.mul_comm 2 p,pow_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right hT (sq_nonneg _))) hp.le

end BeyondBox.MarkedThreshold
