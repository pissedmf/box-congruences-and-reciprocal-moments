module

public import BeyondBox.DivisorProfile.Main
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Repeated prime powers contribute a tight error
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction Filter MeasureTheory
open scoped Classical

namespace BeyondBox.DivisorBoundary

open BeyondBox.DivisorProfile

theorem entropy_pos {r : ℕ} (hr : 0 < r) : 0 < entropy r := by
  apply Real.log_pos
  linarith [show (0:ℝ) < r by exact_mod_cast hr]

theorem nat_bernoulli (r k : ℕ) : r*k + 1 ≤ (r+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    nlinarith [Nat.zero_le (r*k*r)]

theorem tau_formula {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (n^r).divisors.card = ∏ p ∈ n.primeFactors, (r * n.factorization p + 1) := by
  rw [Nat.card_divisors (pow_ne_zero r hn.ne'), Nat.primeFactors_pow _ hr.ne',
    Nat.factorization_pow]
  simp only [smul_apply, smul_eq_mul]

theorem tau_le {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (n^r).divisors.card ≤ (r+1) ^ cardFactors n := by
  rw [tau_formula hn hr, cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun _ _ => nat_bernoulli _ _

theorem le_tau {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (r+1) ^ cardDistinctFactors n ≤ (n^r).divisors.card := by
  rw [tau_formula hn hr, cardDistinctFactors_eq_card_primeFactors, ← prod_const]
  refine prod_le_prod fun p hp => ?_
  have hp' : 0 < n.factorization p := by
    rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp') _

theorem log_tau_sandwich {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    entropy r * cardDistinctFactors n ≤ Real.log (n^r).divisors.card ∧
    Real.log (n^r).divisors.card ≤ entropy r * cardFactors n := by
  have h₁ := Real.log_le_log
    (show (0:ℝ) < ↑((r+1)^cardDistinctFactors n) by positivity)
    (Nat.cast_le.mpr (le_tau hn hr))
  have h₂ := Real.log_le_log (Nat.cast_pos.mpr (tau_pos r hn))
    ((Nat.cast_le (α := ℝ)).mpr (tau_le hn hr))
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow] at h₁ h₂
  unfold entropy
  exact ⟨by rwa [mul_comm], by rwa [mul_comm]⟩

/-- The integer is squarefree after dividing out the square of a small integer. -/
def SmallSquare (K n : ℕ) : Prop := ∀ d : ℕ, d^2 ∣ n → d ≤ K

def excessBound (K : ℕ) := 2 * ∑ d ∈ Icc 1 K, cardFactors d

theorem SmallSquare.excess {n K : ℕ} (h : SmallSquare K n) (hn : 0 < n) :
    cardFactors n ≤ cardDistinctFactors n + excessBound K := by
  obtain ⟨a,d,ha,hd,he,hf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hdK := h d ⟨a,he.symm⟩
  have hh : cardFactors d ≤ ∑ j ∈ Icc 1 K, cardFactors j :=
    single_le_sum (f := fun j => cardFactors j) (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨hd,hdK⟩)
  have h₁ : cardFactors a ≤ cardDistinctFactors n := by
    rw [← (cardDistinctFactors_eq_cardFactors_iff_squarefree ha.ne').mpr hf,
      cardDistinctFactors_eq_card_primeFactors, cardDistinctFactors_eq_card_primeFactors]
    exact card_le_card (Nat.primeFactors_mono (show a ∣ n by rw [← he]; exact dvd_mul_left _ _) hn.ne')
  have h₂ : cardFactors n = 2 * cardFactors d + cardFactors a := by
    rw [← he, cardFactors_mul (pow_ne_zero _ hd.ne') ha.ne', cardFactors_pow]
  unfold excessBound
  omega

theorem square_sum_bound {K N : ℕ} (hK : 0 < K) (hN : K ≤ N) :
    (∑ j ∈ Ico (K+1) (N+1), ((j:ℝ)^2)⁻¹) ≤ (K:ℝ)⁻¹ := by
  let f (j : ℕ) := -(↑(j-1) : ℝ)⁻¹
  refine (sum_le_sum (g := fun j => f (j+1) - f j) ?_).trans ?_
  · intro j hj
    have hj' := (mem_Ico.mp hj).1
    have hj₀ : (1:ℝ) < j := by exact_mod_cast (by omega : 1 < j)
    have hj₁ : 0 < (j:ℝ)-1 := by linarith
    have hj₂ : (0:ℝ) < j := by linarith
    simp only [f, Nat.add_sub_cancel, Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one]
    field_simp
    linarith
  · rw [sum_Ico_sub f (by omega)]
    simp only [f, Nat.add_sub_cancel]
    linarith [show 0 ≤ (N:ℝ)⁻¹ by positivity]

theorem small_square_risk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℝ → Ω → ℕ} (hu : UniformInteger μ n)
    {K : ℕ} (hK : 0 < K) :
    ∀ᶠ X : ℝ in atTop, Risk μ (K:ℝ)⁻¹ (fun ω => SmallSquare K (n X ω) ∧ 0 < n X ω) := by
  filter_upwards [hu, tendsto_nat_floor_atTop.eventually (eventually_ge_atTop K)] with X hX hk
  let S := Ico (K+1) (⌊X⌋₊+1)
  let A (d : ℕ) := {ω | d^2 ∣ n X ω}
  have hsub : {ω | ¬ (SmallSquare K (n X ω) ∧ 0 < n X ω)} ≤ᵐ[μ] ⋃ d ∈ S, A d := by
    filter_upwards [hX.2.1] with ω hw
    obtain ⟨hl,hu'⟩ := mem_Icc.mp hw
    intro h
    have hn : ¬ SmallSquare K (n X ω) := fun h' => h ⟨h',hl⟩
    unfold SmallSquare at hn
    push Not at hn
    obtain ⟨d,hd,hKd⟩ := hn
    have hdn : d ≤ ⌊X⌋₊ := (Nat.le_of_dvd hl
      ((show d ∣ d^2 by simp [sq]).trans hd)).trans hu'
    exact Set.mem_biUnion (x := d) (mem_Ico.mpr ⟨hKd,Nat.lt_succ_of_le hdn⟩) hd
  refine (DivisorPoisson.measureReal_mono_ae hsub).trans
    ((measureReal_biUnion_finset_le S A).trans ((sum_le_sum ?_).trans (square_sum_bound hK hk)))
  intro d hd
  have hd' : 0 < d := by have := (mem_Ico.mp hd).1; omega
  simpa only [Nat.cast_pow] using DivisorPoisson.measureReal_dvd hX.1 hX.2.1 hX.2.2
    (show 0 < d^2 by positivity)

end BeyondBox.DivisorBoundary
