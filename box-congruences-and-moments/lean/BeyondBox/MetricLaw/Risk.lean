module

public import BeyondBox.MetricLaw.Budget

/-!
# A common probability bound over an entire mesh
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

theorem risk (hg : 1 < γ) (h₂ : γ ≤ 2) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hj : 0 < j) (hl : j ≤ m) (hu : m ≤ j+1) (hn : 2 ≤ size γ m)
    (he : H (cap j)^4 ≤ 18^4*(j:ℝ)^s)
    (hi : i ∈ mesh γ X) (neg : Bool) :
    volume.real (failure neg δ (size γ m) (width γ i)) ≤
      coeff δ * ((j:ℝ)^(1+s)/(γ^j)^2 * γ^i + 1/(j:ℝ)^4) := by
  let N := size γ m
  let p := width γ i
  let u := left neg p
  have hp : 0 < p := width_pos hg i
  have hp' : p ≤ 1 := (width_le hg hi).trans (by norm_num)
  have hN : 0 < N := size_pos hg _
  have h₀ := zero_lt_one.trans hg
  have hh := sample_log hg h₂ hj hl hu
  have hv := (harmonic_log hn).1
  have hw := (harmonic_log hn).2
  have h₁ : H (N^2) ≤ 18*j := by unfold N; linarith
  have hh' : H (2*N) ≤ 18*j := by unfold N; linarith
  have hc := coeff_pos hd
  rw [failure,← law_real,mul_add]
  rcases le_total ((j:ℝ)^8) (4*p*N^2) with ha | ha
  · exact (wide hp hp' hN hd hj h₁ ha u).trans (le_add_of_nonneg_left (by positivity))
  have hz : 2*↑(N^2:ℕ)*(|u|+p) ≤ (cap j:ℝ) := by
    have hb : |u| ≤ p := by cases neg <;> simp [u,left,abs_of_pos hp,hp.le]
    rw [cap,Nat.cast_pow,Nat.cast_pow]
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (N:ℝ))]
  refine (trimmed hN hp hp' hd hd' hz hj).trans (add_le_add ?_ ?_)
  · have hT := expense_cap hj hh' he
    have hG : γ^j ≤ (N:ℝ) := (span hg h₂ hl hu).1
    trans 4*(250000000000*(j:ℝ)^(1+s))/(δ^2*(γ^j)^2*p)
    · gcongr
    unfold coeff p width
    exact le_of_eq (by field_simp; norm_num)
  have ht : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hH := H_nn (2*N)
  trans 40*(18*(j:ℝ))^2/(δ^2*(j:ℝ)^8)
  · gcongr
  unfold coeff
  field_simp
  nlinarith

end Spectrum

end BeyondBox.Pairs
