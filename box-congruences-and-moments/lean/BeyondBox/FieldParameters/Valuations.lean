module

public import BeyondBox.FieldParameters.Sieve
public import Mathlib.Data.Nat.Squarefree

/-!
# Equivalence to the prescribed valuation and auxiliary square tests
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

variable {B F K k d : ℕ}

theorem factor_split (hK : 0 < K) (hk : k ∣ K) (p : ℕ) :
    K.factorization p = k.factorization p + (K/k).factorization p := by
  have h := Nat.pos_of_dvd_of_pos hk hK
  have hq := Nat.div_pos (Nat.le_of_dvd hK hk) h
  have he := Nat.factorization_mul h.ne' hq.ne'
  rw [Nat.mul_div_cancel' hk] at he
  rw [he, add_apply]

theorem accepts_iff (hK : 0 < K) (hk : 0 < k) :
    accepts B K k d ↔ (B * k).Coprime d ∧
      (∀ p : ℕ, p.Prime → p ∣ B*k → K.factorization p = k.factorization p) ∧ d ∣ K := by
  constructor
  · rintro ⟨h, hc, hd⟩
    refine ⟨hc.of_dvd_right hd, ?_, hd.trans (Nat.div_dvd_of_dvd h)⟩
    intro p hp hpb
    have hn := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpb)
    rw [factor_split hK h p, Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  · rintro ⟨hc, h, hd⟩
    have hdiv : k ∣ K := by
      refine (Nat.factorization_le_iff_dvd hk.ne' hK.ne').mp fun p ↦ ?_
      by_cases hp : p.Prime
      · by_cases hpk : p ∣ k
        · exact (h p hp (dvd_mul_of_dvd_right hpk B)).ge
        · rw [Nat.factorization_eq_zero_of_not_dvd hpk]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    have hq := Nat.div_pos (Nat.le_of_dvd hK hdiv) hk
    refine ⟨hdiv, Nat.coprime_of_dvd ?_, ?_⟩
    · intro p hp hpb hpd
      have he := h p hp hpb
      have h' := hp.factorization_pos_of_dvd hq.ne' hpd
      rw [factor_split hK hdiv p] at he
      omega
    · have hck := (Nat.coprime_mul_iff_left.mp hc).2.symm
      exact hck.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hdiv]; exact hd)

theorem square_iff (hF : 0 < F) (hK : 0 < K) (hd : Squarefree d)
    (he : ∀ p : ℕ, K.factorization p = F.factorization p - 1) :
    d ∣ K ↔ d^2 ∣ F := by
  rw [← Nat.factorization_le_iff_dvd hd.ne_zero hK.ne',
    ← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd.ne_zero) hF.ne', Nat.factorization_pow]
  constructor
  · intro h p
    have h' := h p
    rw [he] at h'
    have hb := hd.natFactorization_le_one p
    rw [smul_apply, smul_eq_mul]
    omega
  · intro h p
    have h' := h p
    rw [smul_apply, smul_eq_mul] at h'
    rw [he]
    omega

theorem accepts_valuation (hF : 0 < F) (hK : 0 < K) (hk : 0 < k)
    (hd : ArithmeticFunction.moebius d ≠ 0)
    (he : ∀ p : ℕ, K.factorization p = F.factorization p - 1) :
    accepts B K k d ↔ (B*k).Coprime d ∧
      (∀ p : ℕ, p.Prime → p ∣ B*k → F.factorization p - 1 = k.factorization p) ∧ d^2 ∣ F := by
  rw [accepts_iff hK hk,
    square_iff hF hK (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hd) he]
  simp only [he]

/-- The single modulus can absorb fixed bad-prime overhead through B.
At good primes dividing k we need at most a+2 digits. -/
theorem precision (hB : 0 < B) (hk : 0 < k) (hd : 0 < d) (p : ℕ) :
    let q := B * k ^ 3 * d ^ 2
    2 * d.factorization p ≤ q.factorization p ∧
    (p.Prime → p ∣ k → k.factorization p + 2 ≤ q.factorization p) ∧
    k.factorization p + B.factorization p ≤ q.factorization p := by
  simp only [Nat.factorization_mul (by positivity : B * k ^ 3 ≠ 0)
    (by positivity : d ^ 2 ≠ 0), Nat.factorization_mul hB.ne' (by positivity : k ^ 3 ≠ 0),
    Nat.factorization_pow, add_apply, smul_apply, smul_eq_mul]
  refine ⟨by omega, ?_, by omega⟩
  intro hp hpk
  have he := hp.factorization_pos_of_dvd hk.ne' hpk
  omega

end BeyondBox.FieldParameters
