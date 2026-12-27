module

public import BeyondBox.MarkedComparison.Windows

/-!
# Localized marked comparison under the Hughes estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι ζ γ : Type*} [Fintype ι]

/-- Finite form of the prime part of Hughes, Theorems 12 and 36.
For a dyadic piece use the difference of the weights, extended by zero. -/
def Hughes (H : Finset ℕ) (A : Finset (ι → ℕ)) (D : ℕ → (ι → ℕ) → ℝ) (E : ℝ) : Prop :=
  ∀ ξ : ℕ → ℂ, (∀ p, ‖ξ p‖ ≤ 1) → ∑ h ∈ H, ‖twist A (D h) ξ‖ ≤ E

/-- Residual tuple multiplicity, with possibly repeated values of h. -/
def mult (Z : Finset ζ) (g : ζ → ℕ) (h : ℕ) := ((Z.filter fun z => g z = h).card : ℝ)

theorem mult_nonneg (Z : Finset ζ) (g : ζ → ℕ) (h : ℕ) : 0 ≤ mult Z g h :=
  Nat.cast_nonneg _

theorem group_sum {H : Finset ℕ} {Z : Finset ζ} {g : ζ → ℕ}
    (hg : ∀ z ∈ Z, g z ∈ H) (f : ℕ → ℝ) :
    ∑ z ∈ Z, f (g z) = ∑ h ∈ H, mult Z g h * f h := by
  calc
    _ = ∑ z ∈ Z, ∑ h ∈ H, if g z = h then f h else 0 := by
      refine sum_congr rfl fun z hz => ?_
      simp [hg z hz]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      simp only [← sum_filter, sum_const, nsmul_eq_mul, mult]

private theorem truncate {d e w P : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hew : e ≤ w) (hP : 0 < P) :
    d * e ≤ P * e + d ^ 2 * w / P := by
  rcases le_total d P with h | h
  · exact (mul_le_mul_of_nonneg_right h he).trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sq_nonneg _) (he.trans hew)) hP.le))
  · apply le_add_of_nonneg_of_le (mul_nonneg hP.le he)
    rw [le_div_iff₀ hP]
    calc
      _ = (P * d) * e := by ring
      _ ≤ _ := mul_le_mul (by rw [sq]; exact mul_le_mul_of_nonneg_right h hd) hew he (sq_nonneg _)

theorem Hughes.with_multiplicity {H : Finset ℕ} {A : Finset (ι → ℕ)}
    {D : ℕ → (ι → ℕ) → ℝ} {E P W : ℝ} (h : Hughes H A D E)
    {Z : Finset ζ} {g : ζ → ℕ} (hg : ∀ z ∈ Z, g z ∈ H)
    (hP : 0 < P) (hW : ∑ h ∈ H, mult Z g h ^ 2 * ∑ p ∈ A, |D h p| ≤ W)
    {ξ : ℕ → ℂ} (hξ : ∀ p, ‖ξ p‖ ≤ 1) :
    ∑ z ∈ Z, ‖twist A (D (g z)) ξ‖ ≤ P * E + W / P := by
  rw [group_sum hg (fun h => ‖twist A (D h) ξ‖)]
  refine (sum_le_sum (fun i _ => truncate (mult_nonneg Z g i)
    (norm_nonneg _) (twist_le A (D i) hξ) hP)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (h ξ hξ) hP.le)
    (div_le_div_of_nonneg_right hW hP.le)

/-- Prime-to-sift estimate with arbitrary residual-dependent endpoints.
Even the cell labels may depend on the complete residual tuple. -/
theorem Hughes.localized {H : Finset ℕ} {A : Finset (ι → ℕ)}
    {D : ℕ → (ι → ℕ) → ℝ} {E P W F : ℝ} (h : Hughes H A D E)
    {Z : Finset ζ} {g : ζ → ℕ} (hg : ∀ z ∈ Z, g z ∈ H)
    (hP : 0 < P) (hW : ∑ h ∈ H, mult Z g h ^ 2 * ∑ p ∈ A, |D h p| ≤ W)
    {X : ℕ} (hp : ∀ p ∈ A, ∀ i, 0 < p i) (hX : ∀ p ∈ A, ∏ i, p i ≤ X)
    {C : ζ → Finset γ} (hF : 0 ≤ F) (hC : ∀ z ∈ Z, ((C z).card : ℝ) ≤ F)
    {a b : ζ → γ → ℕ} (hab : ∀ z ∈ Z, ∀ c ∈ C z, a z c ≤ b z c ∧ b z c ≤ X) :
    ∑ z ∈ Z, ∑ c ∈ C z, |∑ p ∈ cell A (a z c) (b z c), D (g z) p| ≤
      F * (4 * (1 + Real.log (period (Fintype.card ι) X)) * (P * E + W / P)) := by
  let n := period (Fintype.card ι) X
  let t (z : ζ) (j : ℕ) := ‖twist A (D (g z)) (phase (Fintype.card ι) X j)‖
  have ht (j : ℕ) : ∑ z ∈ Z, t z j ≤ P * E + W / P := by
    exact h.with_multiplicity hg hP hW (ξ := phase (Fintype.card ι) X j) (fun p => (phase_norm _ _ _ p).le)
  have he : 0 ≤ P * E + W / P := (sum_nonneg (s := Z) (fun z _ => show 0 ≤ t z 0 from
    norm_nonneg _)).trans (ht 0)
  calc
    _ ≤ ∑ z ∈ Z, F * ∑ j ∈ range n, 2 * envelope n j * t z j := by
      refine sum_le_sum fun z hz => ?_
      have hb (c : γ) (hc : c ∈ C z) := cell_bound (D (g z)) hp hX
        (hab z hz c hc).1 (hab z hz c hc).2
      refine (sum_le_sum hb).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hC z hz) (sum_nonneg (fun j _ =>
        mul_nonneg (mul_nonneg (by norm_num) (envelope_nonneg _ j)) (norm_nonneg _)))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ hF
      calc
        _ ≤ ∑ j ∈ range n, 2 * envelope n j * (P * E + W / P) := by
          refine sum_le_sum fun j _ => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (ht j)
            (mul_nonneg (by norm_num) (envelope_nonneg _ _))
        _ ≤ _ := by
          rw [← sum_mul, ← mul_sum]
          apply mul_le_mul_of_nonneg_right _ he
          change 2 * ∑ j ∈ range n, envelope n j ≤ 4 * (1 + Real.log n)
          linarith [envelope_sum n]

end BeyondBox.MarkedComparison
