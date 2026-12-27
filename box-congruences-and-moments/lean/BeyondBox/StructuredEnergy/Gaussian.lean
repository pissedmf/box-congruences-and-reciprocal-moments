module

public import BeyondBox.StructuredEnergy.Hecke
public import Mathlib.Data.Nat.Totient

/-!
# The Gaussian mixed estimate at the balanced scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {p H : ℕ} {ε δ C A : ℝ}

private theorem balanced_power (hε : 0 < ε) (hδ : δ ≤ ε / 4)
    (hH : 0 < H) (hp : 1 ≤ p) (hu : p < (H+1)^4) :
    ((p:ℝ)^δ)^2 ≤ 16^(ε/2) * ((H:ℝ)^2)^ε := by
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp₂ : (p:ℝ) ≤ 16 * ((H:ℝ)^2)^2 := by
    have he : p ≤ (2*H)^4 := hu.le.trans (Nat.pow_le_pow_left (by omega) _)
    have he' : (p:ℝ) ≤ (2*(H:ℝ))^4 := by exact_mod_cast he
    exact he'.trans (le_of_eq (by ring))
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (p:ℝ))]
  calc
    _ ≤ (p:ℝ)^(ε/2) := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num; linarith)
    _ ≤ (16 * ((H:ℝ)^2)^2)^(ε/2) :=
      Real.rpow_le_rpow (by positivity) hp₂ (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast_mul (sq_nonneg (H:ℝ)),
        show ((2:ℕ):ℝ)*(ε/2) = ε by push_cast; ring]

private theorem balanced_cost {p H E W T : ℝ} (hp : 1 ≤ p) (hH : 1 ≤ H)
    (hT : 0 < T) (hW : 0 ≤ W) (hw : W ≤ H^2) (ht : H^4 ≤ 2*T)
    (hε : 0 < ε) (hs : (p^δ)^2 ≤ 16^(ε/2) * (H^2)^ε)
    (he : T * E ≤ (24 * H^2)^2 * W^2 + (4 * (C * p^δ * (A * H)))^2 * (T * W)) :
    E ≤ (1152 + 16 * C^2 * A^2 * 16^(ε/2)) * (H^2)^ε * ((H^2)^2 + (H^2)^4 / p) := by
  have hn : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have h₁ : 1 ≤ (H ^ 2)^ε := Real.one_le_rpow hn hε.le
  have hp₀ : 0 < p := by linarith
  apply le_of_mul_le_mul_left _ hT
  apply he.trans
  calc
    _ = 576 * H^4 * W^2 + 16 * C^2 * A^2 * (p^δ)^2 * H^2 * T * W := by ring
    _ ≤ 576 * (2*T) * (H^2)^2 + 16 * C^2 * A^2 * (16^(ε/2) * (H^2)^ε) * H^2 * T * H^2 := by
      gcongr
    _ ≤ 576 * (2*T) * (H^2)^2 * (H^2)^ε +
        16 * C^2 * A^2 * (16^(ε/2) * (H^2)^ε) * H^2 * T * H^2 := by
      exact add_le_add (le_mul_of_one_le_right (by positivity) h₁) le_rfl
    _ = T * ((1152 + 16 * C^2 * A^2 * 16^(ε/2)) * (H^2)^ε * (H^2)^2) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- The local, scale-explicit assertion. The inequalities on H express the
floor condition at p to the power 1/4. -/
theorem gaussian_mixed [Fact p.Prime] {τ : ZMod p}
    (hτ : τ ^ 2 = -1) (hH : 0 < H) (hp : H^4 ≤ p) (hu : p < (H+1)^4)
    (hε : 0 < ε) (hδ : δ ≤ ε/4) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hg : HeckeGRH τ) (hl : ChandeeEstimate τ δ C) (hm : MellinShift τ H A) :
    Mixed (diff (progression τ H)) (H^2)
      ((1152 + 16 * C^2 * A^2 * 16^(ε/2)) * ((H:ℝ)^2)^ε *
        (((H:ℝ)^2)^2 + ((H:ℝ)^2)^4 / p)) := by
  intro W hw hW
  have hp' : p.Prime := Fact.out
  have hp₂ := hp'.two_le
  have ht : H^4 ≤ 2 * p.totient := by rw [Nat.totient_prime hp']; omega
  apply balanced_cost _ _ _ (by positivity) (by exact_mod_cast hW)
    (by exact_mod_cast ht) hε (balanced_power hε hδ hH hp'.pos hu)
    (hecke_comparison hc ha hτ hH hg hl hm hw)
  · exact_mod_cast hp'.pos
  · exact_mod_cast hH
  · exact_mod_cast Nat.totient_pos.mpr hp'.pos

/-- Uniform statement with the three external analytic inputs individually
quantified. In particular, no mixed-energy estimate is assumed. -/
theorem gaussian_uniform
    (grh : ∀ (p : ℕ) [Fact p.Prime] (τ : ZMod p), τ ^ 2 = -1 → HeckeGRH τ)
    (chandee : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : ℕ) [Fact p.Prime] (τ : ZMod p), τ ^ 2 = -1 → ChandeeEstimate τ δ C)
    (mellin : ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : ℕ) [Fact p.Prime] (τ : ZMod p),
      τ ^ 2 = -1 → ∀ H : ℕ, 0 < H → MellinShift τ H A)
    (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ) [Fact p.Prime] (τ : ZMod p) (H : ℕ),
      τ ^ 2 = -1 → 0 < H → H^4 ≤ p → p < (H+1)^4 →
      let n := H^2
      (progression τ H).card = n ∧
      (progression τ H + progression τ H).card ≤ 4*n ∧
      Mixed (diff (progression τ H)) n (B * (n:ℝ)^ε * ((n:ℝ)^2 + (n:ℝ)^4 / p)) := by
  obtain ⟨A,ha,hm⟩ := mellin
  obtain ⟨C,hc,hl⟩ := chandee (min (ε/4) 1) (by positivity) (min_le_right _ _)
  refine ⟨1152 + 16 * C^2 * A^2 * 16^(ε/2), by positivity, ?_⟩
  intro p hp τ H hτ hH hlo hhi n
  refine ⟨progression_card hτ hH hlo, progression_sum τ H, ?_⟩
  unfold n
  push_cast
  exact gaussian_mixed hτ hH hlo hhi hε (min_le_left _ _) hc ha
    (grh _ τ hτ) (hl _ τ hτ) (hm _ τ hτ H hH)

end BeyondBox.StructuredEnergy
