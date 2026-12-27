module

public import BeyondBox.MarkedComparison.Residue
public import BeyondBox.MarkedComparison.CramerBound

/-!
# From ordinary Bombieri–Vinogradov majorants to arbitrary subintervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

/-- Ordinary maximal reduced-class estimates for Chebyshev theta.
The single external theorem supplies one error bound for each modulus
and a bound on their sum. Modulus 1 is included. -/
structure Distribution (r N : ℕ) (E : ℝ) where
  err : ℕ → ℝ
  nonneg : ∀ e, 0 ≤ err e
  total : ∑ e ∈ Icc 1 N, err e ≤ E
  classBound : ∀ e ∈ Icc 1 N, ∀ a : ℤ, IsCoprime (e:ℤ) a → ∀ t ≤ 2*r,
    |weightedPrefix (primeClass e a) t - (t:ℝ) / e.totient| ≤ err e

namespace Distribution

variable {r N : ℕ} {E B : ℝ} (H : Distribution r N E)

theorem mass (hN : 1 ≤ N) {t : ℕ} (ht : t ≤ 2*r) :
    |weightedPrefix primeTest t - (t:ℝ)| ≤ H.err 1 := by
  have he : primeClass 1 0 = primeTest := by funext p; simp [primeClass,primeTest]
  have h := H.classBound 1 (mem_Icc.mpr ⟨le_rfl,hN⟩) 0 ⟨1,0,by norm_num⟩ t ht
  simpa only [he, Nat.totient_one,Nat.cast_one,div_one] using h

def maximal (hN : 1 < N)
    (hB : (1 + 4 * (1 + 4 * log N) * (1 + log N)) * E ≤ ((r:ℝ)*B/2)*log 2) :
    MaximalTheta r N B where
  err := H.err
  pnt := H.err 1
  pos := H.nonneg 1
  nonneg := H.nonneg
  total := by
    have he : H.err 1 ≤ E :=
      (single_le_sum (fun e _ => H.nonneg e) (mem_Icc.mpr ⟨le_rfl,hN.le⟩)).trans H.total
    have hm : ∑ e ∈ Icc 1 N, H.err 1 / e.totient =
        H.err 1 * ∑ e ∈ Icc 1 N, (e.totient:ℝ)⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => div_eq_mul_inv _ _)
    rw [sum_add_distrib,hm]
    have ht := mul_le_mul he (totient_inv_sum hN)
      (sum_nonneg fun _ _ => by positivity) ((H.nonneg _).trans he)
    refine (add_le_add H.total ht).trans ?_
    exact (le_of_eq (by ring)).trans hB
  mass := fun _ ht => H.mass hN.le ht
  classBound := H.classBound

include H in
theorem prefixes (s : ℤ) (hN : 1 < N)
    (hB : (1 + 4 * (1 + 4 * log N) * (1 + log N)) * E ≤ ((r:ℝ)*B/2)*log 2) :
    PrefixBV s r N B :=
  (H.maximal hN hB).prefixes s

end Distribution

end BeyondBox.MarkedComparison
