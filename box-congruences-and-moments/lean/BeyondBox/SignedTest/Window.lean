module

public import BeyondBox.SignedTest.Budget
public import BeyondBox.SignedTest.Margins

/-!
# Polynomial windows and fixed power margins for the nearby sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open Filter Real SparseSieve

/-- The small auxiliary power absorbs divisors, dyadic levels and logarithms. -/
def smallExponent (α : ℝ) := α/48

theorem smallExponent_pos {α : ℝ} (hα : 0 < α) : 0 < smallExponent α := by
  unfold smallExponent
  positivity

structure Window (N : ℕ) (U L : ℝ) (q : ℕ) (α : ℝ) : Prop where
  positive : 0 < q
  height : U ≤ (N:ℝ)^2
  long : (N:ℝ)^α ≤ U/q
  wide : (N:ℝ)^α ≤ L
  narrow : L < q

variable {N q : ℕ} {U L α : ℝ}

theorem Window.order (h : Window N U L q α) (hα : 0 < α) (hN : 1 < (N:ℝ)) :
    1 < (N:ℝ)^α ∧ (q:ℝ) ≤ U ∧ (N:ℝ)^α ≤ size U L q ∧ size U L q ≤ U := by
  have hq := h.positive
  have h₀ := Real.one_lt_rpow hN hα
  have hw := h₀.le.trans h.long
  have hl := h₀.le.trans h.wide
  have hqu := (one_le_div (show 0 < (q:ℝ) by positivity)).mp hw
  have hu : 0 < U := (show 0 < (q:ℝ) by positivity).trans_le hqu
  refine ⟨h₀,hqu,(h.wide.trans (le_mul_of_one_le_right (by linarith) hw)),?_⟩
  unfold size
  exact (mul_le_mul_of_nonneg_right h.narrow.le (show 0 ≤ U/q by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem Window.margins (h : Window N U L q α)
    (hα : 0 < α) (hN : 1 < (N:ℝ)) :
    let H := (N:ℝ)^(smallExponent α)
    let Y := size U L q
    H^6 ≤ U/q ∧ H^6 ≤ L ∧ H^6 ≤ Y^((1:ℝ)/4) ∧ Y^((3:ℝ)/4)*(H^6)^2 ≤ Y := by
  obtain ⟨h₀,_,hs,_⟩ := h.order hα hN
  have hN₀ : 0 < (N:ℝ) := by linarith
  let H := (N:ℝ)^(smallExponent α)
  let Y := size U L q
  have hY : 1 < Y := h₀.trans_le hs
  have hY₀ : 0 < Y := by linarith
  have h6 : H^6 ≤ (N:ℝ)^(α/4) := by
    unfold H
    rw [← Real.rpow_mul_natCast hN₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    unfold smallExponent
    push_cast
    linarith
  have hx := h6.trans (Real.rpow_le_rpow_of_exponent_le hN.le
    (show α/4 ≤ α by linarith))
  have hz : (N:ℝ)^(α/4) ≤ Y^((1:ℝ)/4) := by
    rw [show α/4 = α*(1/4) by ring,Real.rpow_mul hN₀.le]
    exact Real.rpow_le_rpow (by positivity) hs (by norm_num)
  refine ⟨hx.trans h.long,hx.trans h.wide,h6.trans hz,?_⟩
  have h12 : (H^6)^2 ≤ Y^((1:ℝ)/4) := by
    rw [← pow_mul,show 6*2 = 12 by decide]
    unfold H
    rw [← Real.rpow_mul_natCast hN₀.le,
      show smallExponent α * (12:ℕ) = α/4 by unfold smallExponent; push_cast; ring]
    exact hz
  apply (mul_le_mul_of_nonneg_left h12 (Real.rpow_nonneg hY₀.le _)).trans_eq
  rw [← Real.rpow_add hY₀,show (3:ℝ)/4 + 1/4 = 1 by norm_num,Real.rpow_one]

end BeyondBox.SignedTest
