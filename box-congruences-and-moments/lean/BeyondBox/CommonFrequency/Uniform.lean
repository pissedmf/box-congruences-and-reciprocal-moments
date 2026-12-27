module

public import BeyondBox.CommonFrequency.Rates
public import BeyondBox.CommonFrequency.Orders

/-!
# Two independent translations outside P^(28+2θ+ε) multipliers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Filter Real

/-- Uniform over the two translations, both lengths and the target length. -/
def TwoTranslations (q H K r : ℕ) [NeZero q] (C E : ℝ) : Prop :=
  ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ C ∧
    ∀ a < q, a.Coprime q → a ∉ bad →
      ∀ z n L R : ℕ, n ≤ H → L ≤ H → r ≤ R → R ≤ K → ∀ y : ZMod q,
        |window (row (Ioc z (z+n)) R a) L y - (n:ℝ)/q*L| < E * (H:ℝ)^2/q

theorem Controlled.translations {q H K r : ℕ} [NeZero q] {P G ε θ : ℝ}
    (h : Controlled q H K r P G ε θ)
    (hχ : CharBound q (G^4)) (hb : BoxBound q (G^4)) :
    TwoTranslations q H K r (P^((28:ℝ)+2*θ+ε)) (P^(-θ/3+ε)) := by
  have s := h.toRegime
  have hp := s.pos
  have hg := s.gp
  have hs : 0 < P^(θ/3) := by positivity
  have hc : 0 < 1032*(G^4)^11 := by positivity
  have hd := h.large.trans h.cutoff
  rw [← h.threshold] at hd
  have he : 16 ≤ G^45 := by
    have h' := pow_le_pow_right₀ s.large (by decide : 1 ≤ 45)
    rw [pow_one] at h'
    linarith [h.loss]
  have hl : P^20 ≤ G^45*H := by
    have h' := pow_le_pow_right₀ s.large (by decide : 1 ≤ 45)
    rw [pow_one] at h'
    exact h.hlow.trans (mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))
  obtain ⟨bad,hbad,good⟩ := power_window h.divisor hχ hb s.hr h.target
    (by have := s.hk; omega) (s.hr.trans_le (h.target.trans s.hk)) s.upper s.product
    s.scale hp hs he (by linarith [h.large]) (by rw [← pow_mul]; exact h.persistence)
    h.size hl hd
  refine ⟨bad,hbad.trans ?_,?_⟩
  · rw [mul_assoc (8*(G^45)^3),h.comparison.2,rpow_add hp ((28:ℝ)+2*θ),mul_comm _ (P^ε)]
    exact mul_le_mul_of_nonneg_right h.power_cost (by positivity)
  intro a ha hcop hg z n L R hn hL hr hK y
  refine (good a ha hcop hg z n L R hn hL hr hK y).trans_le ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.error_cost (sq_nonneg _))
    (Nat.cast_nonneg _)

/-- Explicit analytic inputs. The range 0 < θ < 3/2 is where the
exceptional power is less than 31 for small enough ε. -/
theorem uniform_eventually
    (hχ : ∀ η : ℝ, 0 < η → ∀ᶠ q : ℕ in atTop, CharBound q ((q:ℝ)^η))
    (hb : ∀ η : ℝ, 0 < η → ∀ᶠ q : ℕ in atTop, BoxBound q ((q:ℝ)^η))
    {ε θ : ℝ} (he : 0 < ε) (ht : 0 < θ) (ht' : θ < 3/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ H K r,
      Scaled q H K r δ →
      TwoTranslations q H K r (base q ^ ((28:ℝ)+2*θ+ε)) (base q ^ (-θ/3+ε)) := by
  obtain ⟨δ,hd,h⟩ := controlled_eventually he ht (by linarith : θ < 7)
  have hd' : 0 < δ*4/31 := by positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [h,hχ _ hd',hb _ hd'] with q hq ha hb'
  rw [← scale_loss] at ha hb'
  intro _ H K r hs
  exact (hq H K r hs).translations ha hb'


end BeyondBox.CommonFrequency
