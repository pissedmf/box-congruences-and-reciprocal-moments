module

public import BeyondBox.SymmetricCover.DyadicIntegral
public import BeyondBox.SymmetricCover.SlopeLevels

/-!
# Pointwise comparison of the two-adic table with the discriminant weight
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal PadicBorel

variable {u v : ℤ_[2]} {k : ℕ}

theorem dyadic_shell_value (hv : ¬(2 : ℤ_[2]) ∣ v) (n : ℕ) :
    dyadicShell n (u, v) =
      if Level 2 (u ^ 2 - v ^ 2) (n + 3) then
        ENNReal.ofReal ((2 : ℝ) ^ ((1 / 7 : ℝ) * ↑(4 * (n + 3) - indexThree (n + 3))))
      else 0 := by
  have he : (u, v) ∈ onSlope (2 : ℤ_[2]) (shell 2 0 (n + 3)) ↔
      Level 2 (u ^ 2 - v ^ 2) (n + 3) := slope_shell (p := 2) hv
  simp only [dyadicShell, slopeContribution, contribution, indicator, Nat.cast_ofNat, he]

theorem dyadic_sum (hv : ¬(2 : ℤ_[2]) ∣ v) (ha : Level 2 (u ^ 2 - v ^ 2) k) (hk : 3 ≤ k) :
    (∑' n, dyadicShell n (u, v)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((1 / 7 : ℝ) * ↑(4 * k - indexThree k))) := by
  rw [tsum_eq_single (k - 3)]
  · rw [dyadic_shell_value hv, Nat.sub_add_cancel hk, ite_eq_left ha]
  · intro n hn
    rw [dyadic_shell_value hv, ite_eq_right]
    intro h
    have he := h.unique dyadic_prime ha
    omega

theorem dyadic_model (L : DyadicTheory ℤ_[2]) :
    modelWeight (q := 2) L.toCubicTheory L.quad = dyadicTable := by
  funext ⟨u, v⟩
  by_cases hv : (2 : ℤ_[2]) ∣ v
  · have hs (n : ℕ) : dyadicShell n (u, v) = 0 := by
      unfold dyadicShell slopeContribution contribution
      apply indicator_of_notMem
      exact fun h => h.1 hv
    by_cases hu : (2 : ℤ_[2]) ∣ u
    · simp [modelWeight, dyadicTable, hs, contribution, indicator, evenOdd, oddFour,
        oddTwice, unitSet, ball, hu, hv]
    obtain ⟨w, rfl⟩ := hv
    obtain ⟨hA, hD, -, hq⟩ := odd_first (w := w) L dyadic_residues dyadic_prime hu
    have hb : L.quad (resolvent (u ^ 2 - (2 * w) ^ 2) (2 * w)) ≤
        (if (2 : ℤ_[2]) ∣ w then 2 else 3) := by rw [hq]; split <;> decide
    have he := modelWeight_level (q := 2) L.toCubicTheory L.quad (Or.inl hu)
      (level_zero.mpr hA) hD hb
    dsimp only at he
    rw [he, table_even_second L dyadic_prime dyadic_residues hu]
    have hm : (2 : ℤ_[2]) ^ 2 ∣ 2 * w ↔ 2 ∣ w := by
      rw [sq, mul_dvd_mul_iff_left dyadic_prime.ne_zero]
    norm_num at hm
    by_cases hw : (2 : ℤ_[2]) ∣ w <;>
      norm_num [dyadicTable, hs, contribution, indicator, evenOdd, oddFour, oddTwice,
        unitSet, ball, hu, hm, hw]
  have hd := dyadic_unit dyadic_prime (odd_resolvent (u := u) dyadic_residues hv)
  have hq : L.quad (resolvent (u ^ 2 - v ^ 2) v) = 0 :=
    L.odd _ (odd_resolvent dyadic_residues hv)
  have h₄ : ¬(2 : ℤ_[2]) ^ 2 ∣ v := fun e => hv (dvd_trans (dvd_pow_self _ (by decide)) e)
  have base : dyadicTable (u, v) =
      (if (2 : ℤ_[2]) ∣ u then 1 else 0) + ∑' n, dyadicShell n (u, v) := by
    simp [dyadicTable, contribution, indicator, evenOdd, oddFour, oddTwice, unitSet,
      ball, hv, h₄]
  rw [base]
  by_cases hu : (2 : ℤ_[2]) ∣ u
  · have ha : ¬(2 : ℤ_[2]) ∣ u ^ 2 - v ^ 2 := by
      rw [dvd_sub_right (dvd_trans hu (dvd_pow_self _ (by decide)))]
      exact fun e => hv (dyadic_prime.dvd_of_dvd_pow e)
    have he := modelWeight_level (q := 2) L.toCubicTheory L.quad (Or.inr hv)
      (level_zero.mpr ha) (level_zero.mpr hd) hq.le
    have hs (n : ℕ) : dyadicShell n (u, v) = 0 := by
      rw [dyadic_shell_value hv, ite_eq_right (fun e => ha (e.dvd (by omega)))]
    rw [he, ite_eq_left hu]
    simp [hs, loss]
  rw [ite_eq_right hu, zero_add]
  by_cases ha : u ^ 2 - v ^ 2 = 0
  · have hs (n : ℕ) : dyadicShell n (u, v) = 0 := by
      rw [dyadic_shell_value hv, ite_eq_right (fun e => e.ne_zero dyadic_prime ha)]
    simp [modelWeight, ha, hs]
  have hk := padic_level ha
  have he := modelWeight_level (q := 2) L.toCubicTheory L.quad (Or.inr hv)
    hk (level_zero.mpr hd) hq.le
  have het := (dyadic_total L dyadic_prime (padic_local (p := 2)) dyadic_residues hv hk).2
  dsimp only at he het
  rw [he, dyadic_sum hv hk (dyadic_depth dyadic_prime dyadic_residues hu hv hk), loss, het]
  simp [indexThree]

theorem dyadic_integral
    (μ : Measure ℤ_[2]) [IsProbabilityMeasure μ] [IsAddRightInvariant μ]
    (L : DyadicTheory ℤ_[2]) :
    (∫⁻ z, modelWeight (q := 2) L.toCubicTheory L.quad z ∂μ.prod μ) =
      ENNReal.ofReal rawTwo := by
  rw [dyadic_model]
  exact (dyadic_table_integral μ).eq

end BeyondBox.SymmetricCover
