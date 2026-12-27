module

public import BeyondBox.SquareTail.Conditions
public import BeyondBox.SquareTail.Primes

/-!
# Controlling sibling counts by averaging over primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Real

def siblings (B : Finset ℤ) (z : ℤ) (p : ℕ) :=
  B.filter fun y => (p : ℤ) ∣ y - z

def clean (T : ℝ) (B : Finset ℤ) (z b : ℤ) (p : ℕ) :=
  ¬ (p : ℤ) ∣ b ∧ ((siblings B z p).card : ℝ) ≤ T^25

variable {T M : ℝ} {z b : ℤ} {P : Finset ℕ} {B : Finset ℤ}

/-- Exchange the prime and child counts, keeping the diagonal separate. -/
theorem exchange {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ x, DecidablePred (R x)] [∀ y, DecidablePred (fun x => R x y)] :
    ∑ x ∈ A, ((B.filter (R x)).card : ℝ) =
    ∑ y ∈ B, ((A.filter (fun x => R x y)).card : ℝ) := by
  simp only [← sum_boole]
  rw [sum_comm]

theorem pair_sum (hP : ∀ p ∈ P, p.Prime ∧ 1 ≤ log p)
    (hd : ∀ y ∈ B, y ≠ z → log (y-z).natAbs ≤ T)
    (hT : 0 ≤ T) (hB : (B.card : ℝ) ≤ M) :
    ∑ p ∈ P, ((siblings B z p).card : ℝ) ≤ P.card + M*T := by
  unfold siblings
  rw [exchange P B (fun p y => (p:ℤ) ∣ y-z)]
  calc
    _ ≤ ∑ y ∈ B, ((if y = z then (P.card:ℝ) else 0) + T) := by
      refine sum_le_sum fun y hy => ?_
      by_cases h : y = z
      · rw [ite_eq_left h]
        exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_filter_le _ _)) hT
      · rw [ite_eq_right h,zero_add]
        exact few_divisors (sub_ne_zero.mpr h) hP (hd y hy h)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul]
      exact add_le_add (by split <;> simp) (mul_le_mul_of_nonneg_right hB hT)

theorem abundant (hT : 100 ≤ T) (hl : T^25 ≤ M)
    (hP : M ≤ P.card*T^22) : 4*T ≤ P.card := by
  have ht : 1 ≤ T := by linarith
  have h₁ : T^2 ≤ (P.card:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < T^22 by positivity)
    calc
      _ = T^24 := by ring
      _ ≤ T^25 := pow_le_pow_right₀ ht (by decide)
      _ ≤ _ := hl.trans hP
  nlinarith

theorem crowded (hT : 100 ≤ T) (hP : M ≤ P.card*T^22)
    (hs : ∑ p ∈ P, ((siblings B z p).card : ℝ) ≤ P.card + M*T) :
    4 * ((P.filter (fun p => T^25 < ((siblings B z p).card : ℝ))).card : ℝ) ≤ P.card := by
  let F := P.filter (fun p => T^25 < ((siblings B z p).card : ℝ))
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hc : (F.card : ℝ) * T^25 ≤ (P.card:ℝ) + M*T := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ hs
    exact (sum_le_sum (fun p hp => (mem_filter.mp hp).2.le)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
  have h₁ : (4:ℝ) * (1 + T^23) ≤ T^25 := by
    have h₂ : 8 ≤ T^2 := by nlinarith
    have h₃ := one_le_pow₀ (n := 23) ht
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ T^23 by positivity)
    rw [← pow_add, show 23 + 2 = (25 : ℕ) by decide] at h₄
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < T^25 by positivity)
  change 4 * (F.card:ℝ) * T^25 ≤ _
  have h₂ := mul_le_mul_of_nonneg_right hP ht'.le
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) P.card)
  linarith

theorem clean_many (hT : 100 ≤ T) (hl : T^25 ≤ M)
    (hP : M ≤ P.card*T^22) (hp : ∀ p ∈ P, p.Prime ∧ 1 ≤ log p)
    (hb : b ≠ 0) (hlog : log b.natAbs ≤ T)
    (hd : ∀ y ∈ B, y ≠ z → log (y-z).natAbs ≤ T) (hB : (B.card : ℝ) ≤ M) :
    (P.card : ℝ) ≤ 2 * ((P.filter (clean T B z b)).card : ℝ) := by
  let F := P.filter (fun p : ℕ => (p : ℤ) ∣ b)
  let G := P.filter (fun p => T^25 < ((siblings B z p).card : ℝ))
  have hbad : P.filter (fun p => ¬clean T B z b p) ⊆ F ∪ G := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    by_cases he : (p : ℤ) ∣ b
    · exact mem_union_left _ (mem_filter.mpr ⟨h₁,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h₁,lt_of_not_ge (fun h => h₂ ⟨he,h⟩)⟩)
  have hf : (F.card : ℝ) ≤ T := few_divisors hb hp hlog
  have hg : 4 * (G.card:ℝ) ≤ P.card :=
    crowded hT hP (pair_sum hp hd (by linarith) hB)
  have hc : (P.card : ℝ) ≤ ((P.filter (clean T B z b)).card:ℝ) + F.card + G.card := by
    have hu := (card_le_card hbad).trans (card_union_le F G)
    have he := card_filter_add_card_filter_not (s := P) (clean T B z b)
    exact_mod_cast (show P.card ≤ (P.filter (clean T B z b)).card + F.card + G.card by omega)
  linarith [abundant hT hl hP]

theorem choose_prime {α : Type*} (S : Finset α) (hP : P.Nonempty)
    (f : α → ℕ → Prop) (h : ∀ x ∈ S, (P.card : ℝ) ≤ 2 * ((P.filter (f x)).card : ℝ)) :
    ∃ p ∈ P, (S.card : ℝ) ≤ 2 * ((S.filter (fun x => f x p)).card : ℝ) := by
  obtain ⟨p,hp,hm⟩ := exists_max_image P
    (fun p => (S.filter (fun x => f x p)).card) hP
  refine ⟨p,hp,?_⟩
  have hh := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, ← mul_sum, exchange S P f] at hh
  have hh' : ∑ q ∈ P, ((S.filter (fun x => f x q)).card : ℝ) ≤
      P.card * ((S.filter (fun x => f x p)).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun q hq => Nat.cast_le.mpr (hm q hq)
  apply le_of_mul_le_mul_right _ (show 0 < (P.card : ℝ) by exact_mod_cast card_pos.mpr hP)
  linarith

end BeyondBox.SquareTail
