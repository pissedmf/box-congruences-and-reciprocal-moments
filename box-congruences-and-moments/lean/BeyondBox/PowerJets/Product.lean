module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Exact finite contact profiles for products
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.PowerJets

variable {η R : Type} [Fintype η] [CommRing R] [IsDomain R] {m : ℕ}

/-- Orders may be truncated at the requested contact length. -/
abbrev Profile (η : Type) [Fintype η] (m : ℕ) :=
  {b : η → Fin (m+1) // ∑ j, (b j).val = m}

private theorem distribute (p : η → R[X]) (h : X^m ∣ ∏ j, p j) :
    ∃ b : η → ℕ, ∑ j, b j = m ∧ ∀ j, X^(b j) ∣ p j := by
  induction m generalizing p with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ m ih =>
    have hx : X ∣ ∏ j, p j := (dvd_pow_self X (Nat.succ_ne_zero m)).trans h
    obtain ⟨i, -, q, hq⟩ := (prime_X.dvd_finsetProd_iff p).mp hx
    let p' := Function.update p i q
    have hprod : ∏ j, p j = X * ∏ j, p' j := by
      rw [← mul_prod_erase _ p (mem_univ i), ← mul_prod_erase _ p' (mem_univ i),
        hq, mul_assoc, show p' i = q from Function.update_self ..]
      congr 2
      exact prod_congr rfl fun j hj => (Function.update_of_ne (mem_erase.mp hj).1 q p).symm
    rw [pow_succ', hprod, mul_dvd_mul_iff_left X_ne_zero] at h
    obtain ⟨b, hb, hd⟩ := ih p' h
    refine ⟨fun j => b j + if i = j then 1 else 0, ?_, fun j => ?_⟩
    · simp [sum_add_distrib, hb]
    · by_cases hij : i = j
      · subst j
        simpa [hq, pow_succ', p'] using mul_dvd_mul_left (X : R[X]) (hd i)
      · simpa [hij, p', Function.update_of_ne (Ne.symm hij)] using hd j

/-- This includes zero factors, the empty product, and contact of order zero. -/
theorem divides_prod (p : η → R[X]) :
    X^m ∣ ∏ j, p j ↔ ∃ b : Profile η m, ∀ j, X^(b.val j).val ∣ p j := by
  constructor
  · intro h
    obtain ⟨b, hb, hd⟩ := distribute p h
    have bound (j : η) : b j < m+1 := by
      apply Nat.lt_succ_of_le
      exact (single_le_sum (f := b) (fun i _ => Nat.zero_le _) (mem_univ j)).trans_eq hb
    exact ⟨⟨fun j => ⟨b j, bound j⟩, hb⟩, hd⟩
  · rintro ⟨b, hb⟩
    have h := prod_dvd_prod_of_dvd (s := univ) (fun j => X^(b.val j).val) p
      (fun j _ => hb j)
    rwa [prod_pow_eq_pow_sum, b.property] at h

end BeyondBox.PowerJets
