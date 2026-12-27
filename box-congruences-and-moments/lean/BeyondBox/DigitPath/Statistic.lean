module

public import BeyondBox.DigitPath.Center

/-!
# An explicit positive-index formula and the asymptotic error
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics BeyondBox.Pairs.Limit BeyondBox.ApproxPath
open scoped Classical

namespace BeyondBox.DigitPath


theorem centredPairs_formula (α s : ℝ) (N : ℕ) :
    centredPairs α s N =
      (((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
        p.1 < p.2 ∧ ∃ k : ℤ, |α*((p.2:ℝ)^2-(p.1:ℝ)^2)-k| ≤ s*(N:ℝ)^(-(11/10:ℝ))).card := by
  unfold centredPairs pairs
  apply congrArg Finset.card
  apply Finset.filter_congr
  rintro ⟨m,n⟩ _
  change (m < n ∧ closeZero _ _ (n^2-m^2)) ↔ (m < n ∧ _)
  apply and_congr_right
  intro h
  unfold closeZero
  rw [Nat.cast_sub (Nat.pow_le_pow_left h.le 2),Nat.cast_pow,Nat.cast_pow]

theorem CentreLaw.error {α : ℝ} (h : CentreLaw α) {s : ℝ} (hs : 0 < s) :
    (fun N : ℕ => (centredPairs α s N:ℝ) - s*(N:ℝ)^(9/10:ℝ)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^((9/10:ℝ)-1/500)) := by
  obtain ⟨C,_,hC⟩ := h _ hs
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hC] with N hN
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (by positivity : 0 ≤ (N:ℝ)^((9/10:ℝ)-1/500))]
  exact hN

end BeyondBox.DigitPath
