module

public import BeyondBox.MovingSupports.Window
public import BeyondBox.MovingSupports.Determinant

/-!
# Bad primes and selecting a prime by weighted averaging
-/

@[expose] public section


noncomputable section

open Finset Real
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {A P : Type}

theorem log_bad {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (Q : ℕ → Prop) {z : ℤ} (hz : z ≠ 0) (hd : ∀ p ∈ P, Q p → (p:ℤ) ∣ z) :
    (∑ p ∈ P, bit (Q p) * log p) ≤ log |(z : ℝ)| := by
  let e (p) : ℕ := if Q p then 1 else 0
  have he (p) : (e p : ℝ) = bit (Q p) := by unfold e bit; split <;> simp
  simp_rw [← he]
  exact log_cost P e hz hp fun p h ↦ by
    by_cases hq : Q p
    · simpa [e,hq] using hd _ h hq
    simp [e,hq]

theorem avg_on (A : Finset P) (f : P → ℝ) :
    (𝔼 x : A, f x) = (∑ x ∈ A, f x) / A.card := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,← attach_eq_univ,sum_attach]

theorem avg_bit (A : Finset P) (Q : P → Prop) [DecidablePred Q] :
    (𝔼 x : A, bit (Q x)) = ((A.filter Q).card : ℝ) / A.card := by
  rw [avg_on A (fun x ↦ bit (Q x)),bit_sum]

theorem retain_half {A : Finset P} (ha : 0 < (A.card : ℝ)) (Q : P → Prop)
    [DecidablePred Q] (h : (𝔼 x : A, bit (¬Q x)) ≤ 1/2) :
    A.card ≤ 2*(A.filter Q).card := by
  rw [avg_bit A (fun x ↦ ¬Q x)] at h
  have h' := (div_le_iff₀ ha).mp h
  have he : (((A.filter Q).card : ℝ) + (A.filter (fun x ↦ ¬Q x)).card) = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) Q
  have : (A.card : ℝ) ≤ 2*(A.filter Q).card := by linarith
  exact_mod_cast this

variable [Fintype A] [Nonempty A]

theorem average_bad {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {ε B : ℝ} (he : 0 < ε) (hB : 0 ≤ B)
    (hs : ∀ p ∈ P, B ≤ ε*p) (good : ℕ → A → Prop) {L : ℝ} (hl : 0 ≤ L)
    (hb : ∀ x, (∑ p ∈ P, bit (¬good p x) * log p) ≤ B*L) :
    (∑ p ∈ P, weight p * (𝔼 x, bit (¬good p x))) ≤ ε*L := by
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun x _ ↦ ?_
  by_cases h0 : B = 0
  · have h : ∑ p ∈ P, weight p * bit (¬good p x) ≤
        ∑ p ∈ P, bit (¬good p x) * log p := by
      refine sum_le_sum fun p h ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (div_le_self (log_nonneg
        (by exact_mod_cast (hp p h).one_le)) (by exact_mod_cast (hp p h).one_le)) (bit_nn _)
    exact (h.trans (hb x)).trans (by rw [h0,zero_mul]; positivity)
  have h0' : 0 < B := lt_of_le_of_ne hB (Ne.symm h0)
  calc
    _ ≤ ∑ p ∈ P, (ε/B) * (bit (¬good p x) * log p) := by
      refine sum_le_sum fun p h ↦ ?_
      have hz : 0 < (p:ℝ) := by exact_mod_cast (hp p h).pos
      have hl' := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (hp p h).one_le)
      have hh : 1/(p:ℝ) ≤ ε/B :=
        (div_le_div_iff₀ hz h0').mpr (by rw [one_mul]; exact hs p h)
      unfold weight
      convert mul_le_mul_of_nonneg_right hh (mul_nonneg (bit_nn (¬good p x)) hl') using 1
      ring
    _ = (ε/B) * ∑ p ∈ P, bit (¬good p x) * log p := by rw [mul_sum]
    _ ≤ (ε/B) * (B*L) := mul_le_mul_of_nonneg_left (hb x) (by positivity)
    _ = _ := by field_simp

omit [Nonempty A] in
theorem weighted_choice {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {δ : ℝ} (hm : 4*δ ≤ ∑ p ∈ P, weight p)
    (good heavy : ℕ → A → Prop)
    (hg : (∑ p ∈ P, weight p * (𝔼 x, bit (¬good p x))) ≤ δ)
    (hh : (∑ p ∈ P, weight p * (𝔼 x, bit (heavy p x))) < δ) :
    ∃ p ∈ P, (𝔼 x, bit (¬(good p x ∧ ¬heavy p x))) ≤ 1/2 := by
  by_contra! h
  have h' : ∑ p ∈ P, weight p * (1/2) ≤ ∑ p ∈ P, weight p *
      ((𝔼 x, bit (¬good p x)) + (𝔼 x, bit (heavy p x))) := by
    refine sum_le_sum fun p ph ↦ mul_le_mul_of_nonneg_left ?_ (weight_nn (hp p ph))
    rw [← expect_add_distrib]
    refine (h p ph).le.trans (expect_le_expect fun x _ ↦ ?_)
    by_cases h₁ : good p x <;> by_cases h₂ : heavy p x <;> simp [bit,h₁,h₂]
  simp_rw [mul_add] at h'
  rw [sum_add_distrib,← sum_mul] at h'
  linarith

end BeyondBox.MovingSupports

end
