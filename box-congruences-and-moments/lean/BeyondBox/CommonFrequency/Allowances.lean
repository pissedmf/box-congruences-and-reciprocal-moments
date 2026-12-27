module

public import BeyondBox.CommonFrequency.PowerScale

/-!
# Uniform conversion from explicit loss factors to powers of P
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Filter Real

structure Controlled (q H K r : ℕ) (P G ε θ : ℝ) : Prop extends Regime q H K r P G where
  divisor : Loss q (G^4)
  slack : G^136 ≤ P^ε
  persistence : G^90 ≤ P^(θ/3)
  cutoff : G^45 ≤ P^((7:ℝ)-θ)

theorem controlled_eventually {ε θ : ℝ} (he : 0 < ε) (ht : 0 < θ) (ht' : θ < 7) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : ℕ in atTop, ∀ H K r, Scaled q H K r δ →
      Controlled q H K r (base q) (base q ^ δ) ε θ := by
  let δ := min (1/4:ℝ) (min (ε/136) (min (θ/270) ((7-θ)/45)))
  have h7 := sub_pos.mpr ht'
  have hd : 0 < δ := by unfold δ; positivity
  have h := min_le_right (1/4:ℝ) (min (ε/136) (min (θ/270) ((7-θ)/45)))
  have hu : δ ≤ ε/136 := h.trans (min_le_left _ _)
  have hv : δ ≤ θ/270 := h.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw : δ ≤ (7-θ)/45 := h.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,hd,?_⟩
  filter_upwards [scale_eventually hd (min_le_left _ _)] with q hq
  intro H K r hs
  have ha := hq.2 _ _ _ hs
  have step (m : ℕ) (b : ℝ) (hb : δ*m ≤ b) : (base q ^ δ)^m ≤ base q ^ b := by
    rw [← rpow_natCast,← rpow_mul ha.pos.le]
    exact rpow_le_rpow_of_exponent_le ha.one hb
  exact ⟨ha,hq.1,step _ _ (by norm_num; linarith),step _ _ (by norm_num; linarith),
    step _ _ (by norm_num; linarith)⟩

variable {q H K r : ℕ} {P G ε θ : ℝ}

namespace Controlled

variable (h : Controlled q H K r P G ε θ)
include h

theorem cap {C : ℝ} {m : ℕ} (hc : C ≤ G) (hm : m + 1 ≤ 136) : C*G^m ≤ P^ε := by
  have hg := h.toRegime.gp
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hg.le m)).trans ?_
  rw [mul_comm,← pow_succ]
  exact (pow_le_pow_right₀ h.toRegime.large hm).trans h.slack

theorem large : 2 * (1032*(G^4)^11) ≤ G^45 := by
  have h' := mul_le_mul_of_nonneg_right h.loss (show 0 ≤ G^44 by positivity)
  linarith only [h']

theorem threshold : P^7 / (P^(θ/3))^3 = P^((7:ℝ)-θ) := by
  have hp := h.toRegime.pos
  rw [rpow_sub hp,← rpow_natCast (P^(θ/3)),← rpow_mul hp.le]
  norm_num

theorem comparison : P^17 * (P^(θ/3))^6 = P^((17:ℝ)+2*θ) ∧
    P^28 * (P^(θ/3))^6 = P^((28:ℝ)+2*θ) := by
  have hp := h.toRegime.pos
  have h' : (P^(θ/3))^6 = P^(2*θ) := by
    rw [← rpow_natCast,← rpow_mul hp.le]
    congr 1
    push_cast
    ring
  rw [h',rpow_add hp,rpow_add hp]
  norm_num

theorem power_cost : 8*(G^45)^3 ≤ P^ε := by
  have hc : 8 ≤ G := le_trans (by norm_num) h.loss
  rw [← pow_mul]
  exact h.cap hc (by decide)

theorem error_cost : (G^45)^2/P^(θ/3) ≤ P^(-θ/3+ε) := by
  have hp := h.toRegime.pos
  have hh : G^90 ≤ P^ε := (pow_le_pow_right₀ h.toRegime.large (by decide : 90 ≤ 136)).trans h.slack
  rw [show -θ/3+ε=ε-θ/3 by ring,rpow_sub hp,← pow_mul]
  exact div_le_div_of_nonneg_right hh (by positivity)

end Controlled


end BeyondBox.CommonFrequency
