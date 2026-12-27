module

public import BeyondBox.HyperCompletion.Weil
public import BeyondBox.Targets.Weights

/-!
# Fourier completion on arbitrary integer intervals
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

open ComplexConjugate

variable {Q : ℕ} [NeZero Q] {a : ℤ} {K : ℕ}

/-- Inversion of the squared product kernel. -/
theorem R_inversion (a : ℤ) (K : ℕ) (z : ZMod Q) :
    (∑ t : ZMod Q, R a K t * char (-(t*z))) = (Q : ℂ) * (‖C a K z‖ : ℂ)^2 := by
  unfold R
  simp only [sum_mul, mul_assoc, ← addition]
  rw [sum_comm]
  have step (n : ZMod Q) : (∑ t : ZMod Q, (‖C a K n‖ : ℂ)^2 *
      char (t*n + -(t*z))) =
      if n = z then (‖C a K n‖ : ℂ)^2 * Q else 0 := by
    rw [← mul_sum]
    simp only [← sub_eq_add_neg, ← mul_sub,
      mul_comm _ (n-z), orthogonal, sub_eq_zero, mul_ite, mul_zero]
  simp only [step, sum_ite_eq', mem_univ, ite_true, mul_comm (Q : ℂ)]

def interval (l : ℤ) (T : ℕ) (t : ZMod Q) : ℂ :=
  ∑ n ∈ Ico l (l + T), char (-(t * (n : ZMod Q)))

theorem interval_norm (l : ℤ) (T : ℕ) (t : ZMod Q) :
    ‖interval l T t‖ = ‖progression t T‖ := by
  have he : interval l T t = conj (char (t * (l : ZMod Q)) *
      ∑ j ∈ range T, char ((j : ZMod Q)*t)) := by
    rw [interval, mul_sum, map_sum]
    symm
    apply sum_bij' (fun (j : ℕ) _ => l + (j : ℤ)) (fun (n : ℤ) _ => (n-l).toNat)
    · intro j hj
      rw [mem_range] at hj
      rw [mem_Ico]
      omega
    · intro n hn
      rw [mem_Ico] at hn
      rw [mem_range]
      omega
    · intro j _
      omega
    · intro n hn
      rw [mem_Ico] at hn
      omega
    · intro j _
      rw [← addition, char_neg, Int.cast_add, Int.cast_natCast, mul_add, mul_comm t (j : ZMod Q)]
  rw [he, RCLike.norm_conj, norm_mul, unit, one_mul, norm_progression_range]

theorem completed_interval (a : ℤ) (K : ℕ) (l : ℤ) (T : ℕ) :
    (Q : ℝ) * (∑ n ∈ Ico l (l + T), ‖C a K (n : ZMod Q)‖^2) =
      ‖∑ t : ZMod Q, R a K t * interval l T t‖ := by
  have h : (∑ t : ZMod Q, R a K t * interval l T t) =
      (↑((Q : ℝ) * (∑ n ∈ Ico l (l + T), ‖C a K (n : ZMod Q)‖^2)) : ℂ) := by
    simp only [interval, mul_sum, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => R_inversion _ _ _
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem sum_nonzero {M : Type*} [AddCommMonoid M] (f : ZMod Q → M) :
    ∑ t ∈ (univ : Finset (ZMod Q)).erase 0, f t = ∑ j ∈ Ico 1 Q, f (j : ZMod Q) := by
  refine sum_bij (fun x _ => x.val) (fun x hx => mem_Ico.mpr
    ⟨ZMod.val_pos.mpr (mem_erase.mp hx).1, x.val_lt⟩)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_
    (fun x _ => by rw [ZMod.natCast_zmod_val])
  intro j hj
  obtain ⟨hl, hu⟩ := mem_Ico.mp hj
  have h := ZMod.val_natCast_of_lt hu
  exact ⟨j, mem_erase.mpr ⟨ZMod.val_pos.mp (by rw [h]; exact hl), mem_univ _⟩, h⟩

/-- A single completion inequality for either pointwise estimate on R.
The hypothesis is only needed at nonzero frequencies. -/
theorem complete_bound (hQ : 1 < Q) (ha : IsCoprime a (Q : ℤ)) (hK : 0 < K)
    {B : ℝ} (hB : 0 ≤ B) (hr : ∀ t : ZMod Q, t ≠ 0 →
      ‖R a K t‖ ≤ B * (Q.gcd t.val : ℝ)) (l : ℤ) (T : ℕ) :
    (∑ n ∈ Ico l (l+T), ‖C a K (n : ZMod Q)‖^2) ≤
      (T : ℝ) * Q / K + B * (Q.divisors.card : ℝ) * height Q := by
  have h₀ : ‖R a K (0 : ZMod Q)‖ * ‖interval l T (0 : ZMod Q)‖ ≤
      (Q : ℝ) * ((T : ℝ) * Q / K) := by
    rw [interval_norm, progression_zero, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (R_zero_le hQ ha hK) (Nat.cast_nonneg T)).trans_eq
      (by ring)
  have h₁ : (∑ t ∈ (univ : Finset (ZMod Q)).erase 0, ‖R a K t‖ * ‖interval l T t‖) ≤
      (Q : ℝ) * (B * (Q.divisors.card : ℝ) * height Q) := by
    rw [sum_nonzero]
    calc
      _ ≤ B * ∑ j ∈ Ico 1 Q, (Q.gcd j : ℝ)*weight Q j := by
        rw [mul_sum]
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hj
        have he := ZMod.val_natCast_of_lt hu
        have hh := hr (j : ZMod Q) (ZMod.val_pos.mp (by rw [he]; exact hl))
        rw [he] at hh
        rw [interval_norm, ← mul_assoc]
        exact mul_le_mul hh (geometric hj T) (norm_nonneg _) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (gcd_total (NeZero.pos Q)) hB).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ (show 0 < (Q : ℝ) by positivity)
  rw [completed_interval, mul_add]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod Q)), add_comm]
  exact add_le_add h₀ h₁

end BeyondBox.HyperCompletion
