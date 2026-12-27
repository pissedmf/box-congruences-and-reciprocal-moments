module

public import BeyondBox.GranvilleCount.System
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Prime-power disintegration of the finite density
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleCount

namespace CRTSystem

variable {X : Type} {R : ℕ → Type} [∀ q, AddCommGroup (R q)]
  (S : CRTSystem X R) {q : ℕ}

theorem prob_prod (P : ℕ → X → Prop)
    (h : ∀ p ∈ q.primeFactors, S.Periodic (p^(q.factorization p)) (P p))
    {s : Finset ℕ} (hs : s ⊆ q.primeFactors) :
    S.prob (∏ p ∈ s, p^(q.factorization p)) (fun x ↦ ∀ p ∈ s, P p x) =
      ∏ p ∈ s, S.prob (p^(q.factorization p)) (P p) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, false_implies, implies_true]
    exact S.prob_true 1 one_ne_zero
  | @insert p s hp ih =>
    obtain ⟨hpq,hs⟩ := insert_subset_iff.mp hs
    have hp' := (Nat.mem_primeFactors.mp hpq).1
    have hc : Nat.Coprime (p^(q.factorization p)) (∏ r ∈ s, r^(q.factorization r)) := by
      rw [Nat.coprime_prod_right_iff]
      intro r hr
      exact Nat.coprime_pow_primes _ _ hp' (Nat.mem_primeFactors.mp (hs hr)).1
        (fun he ↦ hp (he.symm ▸ hr))
    have hn : (∏ r ∈ s, r^(q.factorization r)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero _ (Nat.mem_primeFactors.mp (hs hr)).1.ne_zero
    have hQ : S.Periodic (∏ r ∈ s, r^(q.factorization r)) (fun x ↦ ∀ r ∈ s, P r x) := by
      intro x y he
      exact forall_congr' fun r ↦ forall_congr' fun hr ↦
        (h r (hs hr)).lift (dvd_prod_of_mem (fun t : ℕ ↦ t^(q.factorization t)) hr) x y he
    simp only [prod_insert hp, forall_mem_insert]
    rw [S.prob_crt hc (pow_ne_zero _ hp'.ne_zero) hn (h p hpq) hQ, ih hs]

theorem prob_primes (hq : q ≠ 0) (P : ℕ → X → Prop)
    (h : ∀ p ∈ q.primeFactors, S.Periodic (p^(q.factorization p)) (P p)) :
    S.prob q (fun x ↦ ∀ p ∈ q.primeFactors, P p x) =
      ∏ p ∈ q.primeFactors, S.prob (p^(q.factorization p)) (P p) := by
  simpa only [← Nat.prod_primeFactors_pow_factorization hq] using S.prob_prod P h (Subset.refl _)

end CRTSystem

variable {q u a : ℕ}

theorem factor_dvd (hu : u ≠ 0) (hq : q ≠ 0) (hd : u ∣ q) :
    u ∣ a ↔ ∀ p ∈ q.primeFactors, p^(u.factorization p) ∣ a := by
  refine ⟨fun p₁ p _ ↦ dvd_trans (Nat.ordProj_dvd u p) p₁, fun h ↦ ?_⟩
  by_cases ha : a = 0
  · rw [ha]; exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd hu ha]
  intro p
  by_cases hp : p ∈ q.primeFactors
  · have h' := (Nat.factorization_le_iff_dvd
      (pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero) ha).mpr (h p hp) p
    rwa [Nat.factorization_pow_self (Nat.mem_primeFactors.mp hp).1] at h'
  have h' := (Nat.factorization_le_iff_dvd hu hq).mpr hd p
  have hz : q.factorization p = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hp)
  rw [hz] at h'
  exact h'.trans (Nat.zero_le _)

theorem factor_coprime (hq : q ≠ 0) :
    a.Coprime q ↔ ∀ p ∈ q.primeFactors, a.Coprime p := by
  refine ⟨fun h _ hp ↦ h.of_dvd_right (Nat.mem_primeFactors.mp hp).2.1, fun h ↦ ?_⟩
  have ht : a.Coprime (∏ p ∈ q.primeFactors, p^(q.factorization p)) :=
    Nat.coprime_prod_right_iff.mpr fun p hp ↦ (h p hp).pow_right _
  rwa [← Nat.prod_primeFactors_pow_factorization hq] at ht

end BeyondBox.GranvilleCount
