module

public import BeyondBox.MarkedThreshold.Frame

/-!
# Instantiating both analytic estimates at the chosen common cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

variable {α : Type*} [Fintype α] [DecidableEq α] {s : ℤ} {X d p : ℕ}
    {D : Layout α} {J : Option α → Finset ℕ} {V : Ambient J s X}
    {θ κ T : ℝ} {H : PrimeOffer s θ κ (2*p+2)} {B : ProgressionOffer (p+6)}

namespace Frame

variable (G : Frame D V θ κ T d) (h : Ready H B (Fintype.card α) d T)

include G h in
theorem admissible {x : ℝ} (hx : x ∈ starts V.origin V.windows) :
    H.C * log (log x) ≤ T ∧ 16 * T ≤ (log x)^κ ∧
    (log x)^(H.B:ℝ) ≤ (cutoffSize T (power H d):ℝ) ∧
    (cutoffSize T (power H d):ℝ) ≤ exp ((log x)^(1-κ)) ∧
    exp ((log x)^θ) ≤ D.Y ∧ ∀ u, D.upper u ≤ (log x)^θ := by
  obtain ⟨hl,hu,hk,ht,hθ,hb⟩ := G.window x hx
  have hp := h.pos
  have hpx : 0 < X := by have := G.hX; omega
  refine ⟨?_,hk,?_,?_,?_,hb⟩
  · have hv := log_le_log (hp.trans_le hl) hu
    rw [log_pow] at hv
    have hs := mul_le_mul (le_max_left H.C 0) hv
      (log_nonneg (h.one.trans hl)) (le_max_right H.C 0)
    rw [← mul_assoc] at hs
    exact hs.trans h.start
  · rw [rpow_natCast]
    refine (pow_le_pow_left₀ (hp.le.trans hl) hu H.B).trans ?_
    rw [← pow_mul]
    exact h.cutoff
  · rw [← log_le_iff_le_exp (hp.trans_le h.width_lower)]
    exact (cutoffSize_log h.two h.width).trans ht
  · rw [G.hY]
    exact (exp_le_exp.mpr hθ).trans_eq (exp_log (by exact_mod_cast hpx))

private theorem change_dec {ι : Type*} [Fintype ι] {d₁ d₂ : DecidableEq ι}
    {x C b E : ℝ} {k : ℕ} (h : @Published ι _ d₁ s x θ κ C b E k) :
    @Published ι _ d₂ s x θ κ C b E k := by
  rw [Subsingleton.elim d₂ d₁]
  exact h

set_option maxHeartbeats 500000 in
def estimates : Layout.Literature (Fin H.k) (G.location h) V (T^p) where
  θ := θ
  κ₀ := κ
  C := H.C
  B := H.B
  start := T
  order := sieveOrder T p
  rate := 1 / (2 * (T^p)^2)
  err := fun n => B.constant * ((2^n:ℕ):ℝ) / (log (2^n : ℕ))^(p+6)
  pos := pow_pos h.pos _
  base := h.one
  level := h.level
  lower := fun u => (le_self_pow₀ h.one (by norm_num : 4 ≠ 0)).trans (G.band_lower u)
  admissible := fun _ hx => G.admissible h hx
  prime := by
    intro x hx
    have hl := (G.window x hx).1
    have hp := V.pos.trans_le (starts_bound V.pos hx).1
    have ht := h.threshold.trans (hl.trans ((log_le_sub_one_of_pos hp).trans
      (sub_le_self _ zero_le_one)))
    exact change_dec (H.window h.two ht hl hp h.constant)
  bv := by
    intro n _ hv
    exact B.supply h.base (by positivity) h.large ((G.band_lower hv.choose).trans hv.choose_spec.le)
      (Nat.zero_lt_of_lt h.level) h.level_log
  budget := by
    intro n _ hv
    obtain ⟨u,hu⟩ := hv
    exact progression_budget h.large
      (base_large (by positivity : 0 < (2:ℕ)^n) h.large ((G.band_lower u).trans hu.le)).1
      h.error h.level_log

theorem threshold_precision {Z F : ℝ} (hF : F ≤ Z) (hZ : 64 * (1 + log X) ≤ Z) :
    (G.estimates h).Precision F Z := by
  have hx : 1 ≤ X := by have := G.hX; omega
  have hl := log_natCast_nonneg X
  have ht := h.pos
  refine ⟨hF,?_,?_,?_,?_,?_⟩
  · have hk : (Fintype.card (Option (Fin H.k)):ℝ) ≤ log X := by
      rw [Fintype.card_option,Fintype.card_fin]
      exact h.k.trans G.log_lower
    have h1 := log_le_sub_one_of_pos (show 0 < (Fintype.card (Option (Fin H.k)):ℝ)+1 by positivity)
    have h2 := log_double G.hX hx
    push_cast at h2
    linarith [period_log (Fintype.card (Option (Fin H.k))) X]
  · change (divisions X:ℝ) ≤ Z
    linarith [divisions_le (by exact_mod_cast hx : (1:ℝ) ≤ X)]
  · change 0 ≤ 1 / (2 * (T^p)^2)
    positivity
  · have hs : (s:ℝ) ≤ X := by
      have hs' : s ≤ (X:ℤ) := by have := (shift_le h).trans (G.w_le h); omega
      exact_mod_cast hs'
    change 1 / (2*(T^p)^2) * (V.origin * 2^V.windows) ≤ X / (T^p)^2
    field_simp
    linarith [V.upper]
  · exact sieve_order_error h.large (sieveOrder_bounds h.two h.order).1
      (cutoffSize_log h.two h.width)

end Frame

end BeyondBox.MarkedThreshold
