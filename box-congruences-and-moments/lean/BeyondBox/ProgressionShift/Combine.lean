module

public import BeyondBox.ProgressionShift.Scale

/-!
# Removing the moment exponent and summing the three error terms
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

theorem remove_power {V M U P E T C F X : ℝ} {k : ℕ} (hk : 0 < k)
    (hM : 0 < M) (hU : 0 < U) (hX : 0 < X) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hF : 0 ≤ F)
    (h1 : (V / M)^(2*k) * M^2 ≤ E * T)
    (h2 : T ≤ 2 * C * P^(1/2 : ℝ) * U^(2*k))
    (h3 : E * P^(1/2 : ℝ) * X^(2*k) ≤ F * M^2) :
    V * X ≤ (1 + 2*C*F) * M * U := by
  have ht : (V / M * X / U)^(2*k) ≤ 2*C*F := by
    rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < M^2 by positivity)
    calc
      _ = ((V / M)^(2*k) * M^2) * X^(2*k) := by ring
      _ ≤ (E * (2 * C * P^(1/2 : ℝ) * U^(2*k))) * X^(2*k) :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hE)) (by positivity)
      _ = 2*C * U^(2*k) * (E * P^(1/2 : ℝ) * X^(2*k)) := by ring
      _ ≤ 2*C * U^(2*k) * (F * M^2) := by gcongr
      _ = _ := by ring
  have hv : V / M * X / U ≤ 1 + 2*C*F := by
    rcases le_total (V / M * X / U) 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · exact ((le_self_pow₀ h (show 2*k ≠ 0 by positivity)).trans ht).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [div_le_iff₀ hU, div_mul_eq_mul_div, div_le_iff₀ hM] at hv
  exact hv.trans_eq (by ring)

theorem assemble {P N B U V R d Y G ω : ℝ}
    (hp : 0 < P) (hn : 0 ≤ N) (hb : 0 < B) (hu : 0 < U) (hd : 0 ≤ d)
    (hz : P^ω ≤ B * Y) (hw : P^ω ≤ U)
    (hR : B * U * R ≤ V + N * U + 2 * d * (B * N))
    (hV : V * P^ω ≤ G * (B * N) * U) :
    R ≤ (G + Y + 2*d) * N * P^(-ω) := by
  rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < B * U by positivity)
  calc
    _ = (B * U * R) * P^ω := by ring
    _ ≤ (V + N * U + 2 * d * (B * N)) * P^ω :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = V * P^ω + N * U * P^ω + 2 * d * (B * N) * P^ω := by ring
    _ ≤ G * (B * N) * U + N * U * (B * Y) + 2 * d * (B * N) * U :=
      add_le_add (add_le_add hV (mul_le_mul_of_nonneg_left hz (by positivity)))
        (mul_le_mul_of_nonneg_left hw (by positivity))
    _ = _ := by ring

end BeyondBox.ProgressionShift
