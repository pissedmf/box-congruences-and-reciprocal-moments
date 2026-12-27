module

public import BeyondBox.DigitMatrix.Paths

/-!
# Exponential anti-concentration for dependent digit paths
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.DigitMatrix

/-- Exponent and tilt chosen so that one-column concentration absorbs the
worst normalization when many coordinates have spread distributions. -/
private theorem tilt_choice {M κ : ℝ} (hM : 1 ≤ M) (hκ : 0 < κ) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      2 * δ * M ≤ 1 ∧ δ * m = log m / (8 * M) ∧
      exp (2 * δ * M * m) * (2 * √(m : ℝ)) ≤ κ^2 * m := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (4 * log (2 / κ^2)))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with m hm hm'
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm0 : (0 : ℝ) < m := by linarith
  have hM0 : 0 < M := by linarith
  let δ := log m / (8 * M * m)
  have hδ : 0 < δ := div_pos (log_pos hm1) (by positivity)
  have he : δ * m = log m / (8 * M) := by unfold δ; field_simp
  have hs : 2 * δ * M * m = log m / 4 := by unfold δ; field_simp; ring
  have hdM : 2 * δ * M ≤ 1 := by
    apply le_of_mul_le_mul_right _ hm0
    linarith [log_le_sub_one_of_pos hm0]
  have hd : δ ≤ 1 / 2 := by nlinarith
  refine ⟨by omega, δ, hδ, hd, hdM, he, ?_⟩
  let r := exp (log m / 4)
  have hr : 0 < r := exp_pos _
  have h4 : r^4 = m := by
    unfold r
    rw [← exp_natCast_mul, show (4 : ℕ) * (log m / 4) = log m by push_cast; ring, exp_log hm0]
  have h2 : √(m : ℝ) = r^2 := by
    rw [← h4, show r^4 = (r^2)^2 by ring, sqrt_sq (sq_nonneg r)]
  have hb : 2 ≤ κ^2 * r := by
    have hh : exp (4 * log (2 / κ^2)) ≤ (m : ℝ) :=
      hN.le.trans (Nat.cast_le.mpr hm)
    have hl := log_le_log (exp_pos _) hh
    rw [log_exp] at hl
    have hh' : log (2 / κ^2) ≤ log m / 4 := by linarith
    have hb := exp_le_exp.mpr hh'
    rw [exp_log (by positivity : 0 < 2 / κ^2)] at hb
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hκ)).mp hb
  rw [hs, h2]
  change r * (2 * r^2) ≤ κ^2 * m
  calc
    _ = 2 * r^3 := by ring
    _ ≤ κ^2 * r * r^3 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [← h4]; ring

variable {D : Type*} [Fintype D] [Nonempty D]

/-- For all sufficiently many rows and sufficiently long paths, arbitrary
dependence within a row is allowed under the prefix condition. The constants
work for both digit models, all frequencies and every deterministic omission set. -/
theorem anti_explicit (v : D ↪ ℝ) {C h Δ : ℝ} (hC : 1 ≤ C) (hh : 0 < h)
    (hΔ : 0 < Δ) (hg : ∀ d e, d ≠ e → Δ ≤ |v d - v e|) :
      ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ (wp : (Fin n → D) → ℝ) (dif : Bool) (ξ : Fin m → ℝ) (E : Finset (Fin n)) (R : ℝ),
        (∀ w, 0 ≤ wp w) → (∑ w, wp w) = 1 → PrefixBound wp C h →
        0 < R → (∀ i, R ≤ |ξ i|) → (E.card : ℝ) ≤ h / (8 * Fintype.card D) * n →
        (∑ w : Fin m → Fin n → D with ∀ k ∉ E, |V v dif w k ⬝ᵥ ξ| ≤ Δ * R / 4,
          ∏ i, wp (w i)) ≤ exp (-(h / (32 * Fintype.card D)) * n * log m) := by
  let M : ℝ := Fintype.card D
  have hM : 1 ≤ M := by
    unfold M
    exact_mod_cast (show 1 ≤ Fintype.card D from Fintype.card_pos)
  have hM0 : 0 < M := by linarith
  let κ := h / (16 * M)
  let ρ := h / (8 * M)
  have hκ : 0 < κ := by unfold κ; positivity
  filter_upwards [tilt_choice hM hκ] with m hm
  obtain ⟨hm, δ, hδ, hd, hdM, he, hdecay⟩ := hm
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * log C / h)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro wp dif ξ E R hwp ht hp hR hx hE
  apply le_trans (finite_anti_bound v dif ξ E hwp ht (by linarith : 0 < C) hp
    hΔ hR hg hx hδ hd hdM hκ hm hdecay)
  apply exp_le_exp.mpr
  have hl := (div_le_iff₀ hh).mp (hN.le.trans (Nat.cast_le.mpr hn))
  have hκ' : 4 * κ * M * n = h * n / 4 := by unfold κ; field_simp; ring
  have hρ' : 2 * M * (ρ * n) = h * n / 4 := by unfold ρ; field_simp; ring
  change (E.card : ℝ) ≤ ρ * n at hE
  have hE' := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * M)
  change δ * m * (log C - h * n + 4 * κ * M * n + 2 * M * E.card) ≤ _
  calc
    _ ≤ δ * m * (-h * n / 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [he]; unfold M; ring

/-- The uniform anti-concentration estimate with existential constants. -/
theorem anti_bound (v : D ↪ ℝ) {C h Δ : ℝ} (hC : 1 ≤ C) (hh : 0 < h)
    (hΔ : 0 < Δ) (hg : ∀ d e, d ≠ e → Δ ≤ |v d - v e|) :
    ∃ b ρ : ℝ, 0 < b ∧ 0 < ρ ∧
      ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ (wp : (Fin n → D) → ℝ) (dif : Bool) (ξ : Fin m → ℝ) (E : Finset (Fin n)) (R : ℝ),
        (∀ w, 0 ≤ wp w) → (∑ w, wp w) = 1 → PrefixBound wp C h →
        0 < R → (∀ i, R ≤ |ξ i|) → (E.card : ℝ) ≤ ρ * n →
        (∑ w : Fin m → Fin n → D with ∀ k ∉ E, |V v dif w k ⬝ᵥ ξ| ≤ Δ * R / 4,
          ∏ i, wp (w i)) ≤ exp (-b * n * log m) := by
  exact ⟨h / (32 * Fintype.card D), h / (8 * Fintype.card D), by positivity,
    by positivity, anti_explicit v hC hh hΔ hg⟩

end BeyondBox.DigitMatrix
