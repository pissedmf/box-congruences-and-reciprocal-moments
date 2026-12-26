module

public import BeyondBox.Targets.Character

/-!
# The two ends of a finite geometric progression
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

def weight (q h : ℕ) : ℝ := (q:ℝ)/h + (q:ℝ)/(q-h:ℕ)

theorem weight_nonneg (q h : ℕ) : 0 ≤ weight q h := by unfold weight; positivity

private theorem chord (x : ℝ) :
    ‖Complex.exp (↑(2*x) * Complex.I) - 1‖ ^ 2 = 4 * sin x ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have hc : cos (2*x) = 1-2*sin x^2 := by nlinarith [Real.cos_two_mul x,Real.sin_sq_add_cos_sq x]
  nlinarith [Real.sin_sq_add_cos_sq (2*x)]

private theorem half {p u : ℝ} (hp : 0 < p) (hu : 0 < u) (hs : u ≤ p-u) :
    2*u/p ≤ sin (π*u/p) := by
  have hl : π*u/p ≤ π/2 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hs pi_pos.le]
  convert Real.mul_le_sin (by positivity) hl using 1
  field_simp

private theorem near {p u : ℝ} (hp : 0 < p) (hu : 0 < u) (hl : u < p) :
    2*min u (p-u)/p ≤ sin (π*u/p) := by
  rcases le_total u (p-u) with h|h
  · rw [min_eq_left h]
    exact half hp hu h
  rw [min_eq_right h,← Real.sin_pi_sub]
  rw [show π-π*u/p = π*(p-u)/p by field_simp]
  exact half hp (by linarith) (by linarith)

theorem geometric [NeZero q] (hh : h ∈ Ico 1 q) (n : ℕ) :
    ‖progression (h:ZMod q) n‖ ≤ weight q h := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hh
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hu : (0:ℝ) < h := by exact_mod_cast hl
  have hv : (h:ℝ) < q := by exact_mod_cast hr
  have hc : char (h:ZMod q) = Complex.exp (↑(2*(π*h/q)) * Complex.I) := by
    rw [char,ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
    push_cast
    ring_nf
  have ht := chord (π*h/q)
  rw [← hc] at ht
  have hs : 2*min (h:ℝ) (q-h)/q ≤ ‖char (h:ZMod q) - 1‖ := by
    apply (near hp hu hv).trans
    nlinarith [norm_nonneg (char (h:ZMod q)-1),sq_nonneg (sin (π*h/q))]
  have hm : (0:ℝ) < min (h:ℝ) (q-h) := lt_min hu (sub_pos.mpr hv)
  have hb := (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans (bound (h:ZMod q) n)
  rw [← mul_div_assoc,div_le_iff₀ hp] at hb
  refine le_trans (b := (q:ℝ)/(min (h:ℝ) (q-h))) ?_ ?_
  · rw [le_div_iff₀ hm]
    linarith
  rw [weight,Nat.cast_sub hr.le]
  rcases min_choice (h:ℝ) (q-h) with h₁|h₁
  · rw [h₁]
    exact le_add_of_nonneg_right (div_nonneg hp.le (by linarith))
  rw [h₁]
  exact le_add_of_nonneg_left (by positivity)

end Targets

end BeyondBox.Pairs
