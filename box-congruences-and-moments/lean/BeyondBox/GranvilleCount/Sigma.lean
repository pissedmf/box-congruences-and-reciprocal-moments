module

public import BeyondBox.GranvilleCount.Local

/-!
# Factoring the probability of an exact square part
-/

@[expose] public section

noncomputable section

open Finset Filter ArithmeticFunction
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius

variable {A : ℕ → ℕ → ℝ} {m : ℕ} {B : ℝ}

theorem normalized_product (h : ∀ p : ℕ, p.Prime → 0 < A p 0)
    (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B) (hm : m ≠ 0) :
    HasProd (fun p : Nat.Primes ↦ A p (m.factorization p)) (B * normalized A m) := by
  have hr : HasProd (fun p : Nat.Primes ↦ A p (m.factorization p) / A p 0) (normalized A m) := by
    let f := fun p : ℕ ↦ A p (m.factorization p) / A p 0
    change HasProd (f ∘ Subtype.val (p := (· ∈ {p | Nat.Prime p}))) _
    rw [hasProd_subtype_iff_mulIndicator, normalized, ite_eq_right hm]
    have he : ∏ p ∈ m.primeFactors, {p | Nat.Prime p}.mulIndicator f p =
        ∏ p ∈ m.primeFactors, f p := by
      exact prod_congr rfl (fun p hp ↦ Set.mulIndicator_of_mem (Nat.prime_of_mem_primeFactors hp) _)
    rw [← he]
    refine hasProd_prod_of_ne_finset_one (fun p hp ↦ ?_)
    by_cases hpr : p.Prime
    · have hz : m.factorization p = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hp)
      rw [Set.mulIndicator_of_mem hpr]
      simp only [f, hz, div_self (h p hpr).ne']
    · exact Set.mulIndicator_of_notMem hpr _
  refine (hb.mul hr).congr_fun fun p ↦ ?_
  have h0 := h p p.property
  field_simp

private theorem zero_factor {f : Nat.Primes → ℝ} (p : Nat.Primes) (h : f p = 0) :
    HasProd f 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({p} : Finset Nat.Primes)] with s hs
  exact (prod_eq_zero (hs (mem_singleton_self p)) h).symm

def shift (A : ℕ → ℕ → ℝ) (m p h : ℕ) : ℝ :=
  A p (m.factorization p + h)

def differenced (A : ℕ → ℕ → ℝ) (k : ℕ) : ℝ := (μ k:ℝ) * normalized A k

theorem differenced_mul {x y : ℕ} (hc : x.Coprime y) :
    differenced A (x*y) = differenced A x * differenced A y := by
  simp only [differenced, isMultiplicative_moebius.map_mul_of_coprime hc,
    Int.cast_mul, normalized_mul hc]
  ring

theorem differenced_prime (h : ∀ p : ℕ, p.Prime → 0 < A p 0) {p : ℕ} (hp : p.Prime) :
    A p 0 * ∑' k : ℕ, differenced A (p^k) = A p 0 - A p 1 := by
  rw [tsum_eq_sum (s := {0,1}) (by
    intro k hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    simp [differenced, moebius_apply_prime_pow hp hk.1, hk.2]),
    sum_insert (by decide), sum_singleton, pow_zero, pow_one]
  have he : normalized A p = A p 1 / A p 0 := by
    rw [normalized, ite_eq_right hp.ne_zero, hp.primeFactors, prod_singleton,
      hp.factorization, Finsupp.single_eq_same]
  simp only [differenced, moebius_apply_one, normalized_one, moebius_apply_prime hp,
    Int.cast_one, Int.cast_neg, he]
  have h0 := h p hp
  field_simp
  ring

theorem shifted_law (hA : LocalLaw A)
    (h : ∀ p : ℕ, p.Prime → 0 < shift A m p 0)
    (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B) (hm : m ≠ 0) (k : ℕ) :
    law A B m k = B * normalized A m * normalized (shift A m) k := by
  by_cases hk : k = 0
  · simp [law, hk]
  have hb' : HasProd (fun p : Nat.Primes ↦ shift A m p 0) (B * normalized A m) := by
    simpa only [shift, add_zero] using normalized_product hA.positive hb hm
  have h₁ := normalized_product hA.positive hb (mul_ne_zero hm hk)
  have h₂ := normalized_product h hb' hk
  rw [Nat.factorization_mul hm hk] at h₁
  exact h₁.unique (h₂.congr_fun (fun p ↦ by rw [add_apply, shift]))

theorem LocalLaw.sigma_product (hA : LocalLaw A) (hB : 0 < B)
    (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B) (hm : 0 < m) :
    HasProd (fun p : Nat.Primes ↦
      A p (m.factorization p) - A p (m.factorization p + 1)) (sigma (law A B) m) := by
  by_cases h : ∀ p : ℕ, p.Prime → 0 < shift A m p 0
  · let c := B * normalized A m
    have hc : 0 < c := by
      unfold c
      rw [normalized, ite_eq_right hm.ne']
      refine mul_pos hB (prod_pos (fun p hp ↦ div_pos ?_
        (hA.positive p (Nat.prime_of_mem_primeFactors hp))))
      simpa only [shift, add_zero] using h p (Nat.prime_of_mem_primeFactors hp)
    have ht : (fun k ↦ (μ k:ℝ) * law A B m k) =
        fun k ↦ c * differenced (shift A m) k := by
      funext k
      rw [shifted_law hA h hb hm.ne', differenced]
      unfold c
      ring
    have hs := (hA.density hB).summable_sigma m
    rw [ht] at hs
    have hf : Summable (differenced (shift A m)) := by
      simpa only [inv_mul_cancel_left₀ hc.ne'] using hs.mul_left c⁻¹
    have he := EulerProduct.eulerProduct_hasProd
      (show differenced (shift A m) 1 = 1 by simp [differenced])
      (fun {_ _} hxy ↦ differenced_mul hxy) hf.norm
      (show differenced (shift A m) 0 = 0 by simp [differenced])
    rw [sigma, ht, hf.tsum_mul_left]
    refine ((normalized_product hA.positive hb hm.ne').mul he).congr_fun (fun p ↦ ?_)
    simpa only [shift, add_zero] using (differenced_prime h p.property).symm
  · push Not at h
    obtain ⟨p,hp,hz⟩ := h
    simp only [shift, add_zero] at hz
    have hz' (h : ℕ) : A p (m.factorization p + h) = 0 :=
      le_antisymm ((hA.anti p hp (Nat.le_add_right _ h)).trans hz) (hA.nonneg p hp _)
    have hz'' (k : ℕ) : law A B m k = 0 := by
      by_cases hk : k = 0
      · simp [law, hk]
      have ht := normalized_product hA.positive hb (mul_ne_zero hm.ne' hk)
      exact ht.unique (zero_factor ⟨p,hp⟩ (by
        rw [Nat.factorization_mul hm.ne' hk, add_apply]
        exact hz' _))
    simp only [sigma, hz'', mul_zero, tsum_zero]
    apply zero_factor ⟨p,hp⟩
    exact sub_eq_zero.mpr ((le_antisymm hz (hA.nonneg p hp _)).trans (hz' 1).symm)

theorem LocalLaw.sigma_nonneg (hA : LocalLaw A) (hB : 0 < B)
    (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B) (hm : 0 < m) :
    0 ≤ sigma (law A B) m :=
  (hA.sigma_product hB hb hm).nonneg (fun p ↦
    sub_nonneg.mpr (hA.anti _ p.property (Nat.le_succ _)))

end BeyondBox.GranvilleCount
