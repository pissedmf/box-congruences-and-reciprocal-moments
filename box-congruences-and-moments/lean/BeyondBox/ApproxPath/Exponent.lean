module

public import BeyondBox.ApproxPath.Denominators

/-!
# The sharp irrationality exponent of the selected paths
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.DigitPath
open scoped Classical

namespace BeyondBox.ApproxPath


/-- Approximations by reduced fractions with arbitrarily large denominators. -/
def Frequent (α τ : ℝ) : Prop :=
  ∀ Q : ℕ, ∃ r : ℚ, Q ≤ r.den ∧ |α-(r:ℝ)| < (r.den:ℝ)^(-τ)

variable {A : Law} {f : ℕ → ℕ} {α τ : ℝ}

theorem frequent_two (hf : A.Valid f) : Frequent (value f) 2 := by
  intro Q
  let r := rat f Q
  refine ⟨r,hf.den_lower Q,?_⟩
  rw [Real.rpow_neg (by positivity),Real.rpow_two,← one_div]
  refine lt_of_le_of_ne (hf.approx Q) ?_
  intro he
  have he' : |value f-(r:ℝ)| = 1/(r.den:ℝ)^2 := he
  rcases le_total 0 (value f-(r:ℝ)) with h|h
  · rw [abs_of_nonneg h] at he'
    apply hf.irrational
    refine ⟨r+1/(r.den:ℚ)^2,?_⟩
    push_cast
    linarith
  · rw [abs_of_nonpos h] at he'
    apply hf.irrational
    refine ⟨r-1/(r.den:ℚ)^2,?_⟩
    push_cast
    linarith

theorem ExponentTwo.upper (h : ExponentTwo α) (ht : Frequent α τ) : τ ≤ 2 := by
  by_contra! hτ
  let ε := (τ-2)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨c,hc,hb⟩ := h.2 ε he
  obtain ⟨Q,hQ⟩ := eventually_atTop.1
    (grow (A:=1) (show 1+(-τ) < -1-ε by unfold ε; linarith) hc)
  obtain ⟨r,hq,ha⟩ := ht Q
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hu := hQ r.den hq
  rw [one_mul,Real.rpow_add hd,Real.rpow_one] at hu
  have hv := (mul_lt_mul_of_pos_left ha hd).trans hu
  rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd,mul_sub,Rat.cast_def,
    mul_div_cancel₀ _ hd.ne'] at hv
  exact (hb r.den r.den_pos r.num).not_gt hv

/-- The Diophantine inequalities used in the proof give the actual maximum
of the exponents admitting arbitrarily large reduced denominators. -/
theorem sharp_exponent (hf : A.Valid f) (hc : ∀ n, A.B n ≤ n+4) :
    IsGreatest {τ : ℝ | Frequent (value f) τ} 2 :=
  ⟨frequent_two hf,fun _ h => (exponent_two hf hc).upper h⟩

end BeyondBox.ApproxPath
