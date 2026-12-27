module

public import BeyondBox.MarkedComparison.LogBudget
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Euler products truncated by the logarithmic moment
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

def squarefreeMass (S : Finset ℕ) := ∑ T ∈ S.powerset, (modulus T : ℝ)⁻¹

def squarefreeMoment (S : Finset ℕ) :=
  ∑ T ∈ S.powerset, log (modulus T) * (modulus T : ℝ)⁻¹

theorem squarefreeMass_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) :
    squarefreeMass (insert p S) = (1 + (p:ℝ)⁻¹) * squarefreeMass S := by
  unfold squarefreeMass
  rw [sum_powerset_insert hp, add_mul,one_mul,mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [modulus,prod_insert (notMem_mono (mem_powerset.mp hT) hp),Nat.cast_mul,mul_inv_rev,mul_comm]
  rfl

theorem squarefreeMass_product (S : Finset ℕ) :
    squarefreeMass S = ∏ p ∈ S, (1 + (p:ℝ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp [squarefreeMass,modulus]
  | @insert p S hp ih => rw [squarefreeMass_insert hp,ih,prod_insert hp]

theorem squarefreeMoment_le {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    squarefreeMoment S ≤ (∑ p ∈ S, log p * (p:ℝ)⁻¹) * squarefreeMass S := by
  induction S using Finset.induction_on with
  | empty => simp [squarefreeMoment,modulus]
  | @insert p S hp ih =>
    have hs' (q : ℕ) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have hp' := hs p (mem_insert_self _ _)
    have hm : squarefreeMoment (insert p S) =
        (1 + (p:ℝ)⁻¹) * squarefreeMoment S + log p * (p:ℝ)⁻¹ * squarefreeMass S := by
      unfold squarefreeMoment squarefreeMass
      rw [sum_powerset_insert hp, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun T hT => ?_
      have ht : 0 < modulus T := modulus_pos fun q hq => hs' q (mem_powerset.mp hT hq)
      rw [show modulus (insert p T) = p * modulus T from
        prod_insert (notMem_mono (mem_powerset.mp hT) hp),
        Nat.cast_mul,log_mul (by exact_mod_cast hp'.ne_zero) (by exact_mod_cast ht.ne'), mul_inv_rev]
      ring
    have hn : 0 ≤ squarefreeMass S := sum_nonneg fun _ _ => by positivity
    have hl := log_natCast_nonneg p
    rw [hm,squarefreeMass_insert hp,sum_insert hp]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (ih hs') (show 0 ≤ 1 + (p:ℝ)⁻¹ by positivity)) le_rfl).trans ?_
    have : 0 ≤ log p * (p:ℝ)⁻¹ ^ 2 * squarefreeMass S := by positivity
    linarith

private theorem squarefreeMass_short {w : ℕ} :
    ∑ T ∈ (small w).powerset.filter (fun T => modulus T ≤ w^4),
      (modulus T : ℝ)⁻¹ ≤ 1 + 4 * log w := by
  let C := (small w).powerset.filter (fun T => modulus T ≤ w^4)
  have ht {T : Finset ℕ} (h : T ∈ C) : ∀ p ∈ T, p.Prime :=
    fun p hp => small_prime p (mem_powerset.mp (mem_filter.mp h).1 hp)
  have hi : Set.InjOn modulus ↑C := by
    intro T h U k he
    exact (modulus_factorization (ht h)).symm.trans
      ((congrArg Nat.primeFactors he).trans (modulus_factorization (ht k)))
  have hs : C.image modulus ⊆ Icc 1 (w^4) := by
    intro n hn
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨modulus_pos (ht hT),(mem_filter.mp hT).2⟩
  calc
    _ = ∑ n ∈ C.image modulus, (n:ℝ)⁻¹ := (sum_image hi).symm
    _ ≤ ∑ n ∈ Icc 1 (w^4), (n:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have h (m : ℕ) : ∑ n ∈ Icc 1 m, (n:ℝ)⁻¹ ≤ 1 + log m := by
        simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log m
      have hh := h (w^4)
      rw [Nat.cast_pow,log_pow] at hh
      norm_num at hh
      exact hh

theorem squarefreeMass_le {w : ℕ} (hw : 1 < w) :
    squarefreeMass (small w) ≤ 2 * (1 + 4 * log w) := by
  have hl : 0 < log w := log_pos (by exact_mod_cast hw)
  have hn : 0 ≤ squarefreeMass (small w) := sum_nonneg fun _ _ => by positivity
  have hu := (squarefreeMoment_le (small_prime (w := w))).trans
    (mul_le_mul_of_nonneg_right (prime_log_sum (by omega : 0 < w)) hn)
  have hv : 4 * log w * squarefreeMass (small w) ≤
      4 * log w * (1 + 4 * log w) + squarefreeMoment (small w) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
      (squarefreeMass_short (w := w)) (show 0 ≤ 4 * log w by positivity)) le_rfl)
    unfold squarefreeMass squarefreeMoment
    rw [sum_filter,mul_sum,mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    split
    · exact le_add_of_nonneg_right (mul_nonneg (log_natCast_nonneg _) (by positivity))
    · rename_i he
      rw [mul_zero,zero_add]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h := log_le_log (by positivity : (0:ℝ) < (w:ℝ)^4)
        (by exact_mod_cast le_of_not_ge he : (w:ℝ)^4 ≤ modulus T)
      simpa [log_pow] using h
  apply le_of_mul_le_mul_left _ hl
  linarith

end BeyondBox.MarkedComparison
