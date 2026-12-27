module

public import BeyondBox.MarkedComparison.External

/-!
# Marked comparison from standard distribution and the Hughes estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

variable {ι κ γ β τ : Type*} [Fintype ι] [Fintype κ] [Fintype β]
  {S : Search κ} {Ω : Finset (κ → ℕ)}

theorem Scale.of_logs {X w t : ℕ} {s : ℤ} {P J : ℝ} (hw : 1 < w)
    (hP : 0 < P)
    (hlog : (1 + Real.log X)^((t + 1)^2) ≤ J)
    (hamp : Real.log ((X + s.natAbs : ℕ):ℝ) + 8 * (1 + 4 * Real.log w) ≤ J)
    (hδ : displacement w (X*s.natAbs) ≤ 1/P) :
    Scale X w s t P J := by
  have hl : 1 ≤ 1 + Real.log X := le_add_of_nonneg_right (log_natCast_nonneg X)
  have hc := MarkedComparison.cramer_le hw
  have ha : amplitude w X s ≤ J := by unfold amplitude; linarith
  refine ⟨(one_le_pow₀ hl).trans hlog,hP,?_,?_,?_,ha,?_,hδ⟩
  · rw [← pow_one (1 + Real.log X)]
    exact (pow_le_pow_right₀ hl (one_le_pow₀ (Nat.le_add_left 1 t) : 1 ≤ (t+1)^2)).trans hlog
  · exact (pow_le_pow_right₀ hl (by nlinarith : t ≤ (t+1)^2)).trans hlog
  · exact (pow_le_pow_right₀ hl (Nat.pow_le_pow_left (Nat.le_succ t) 2)).trans hlog
  · unfold amplitude at ha
    linarith [cramer_nonneg (small_prime (w := w)), log_natCast_nonneg (X + s.natAbs)]

/-- The common cutoff w also bounds the selected primes from below.
The external distributions in A are uniform over arbitrary reduced classes,
with no selection, adaptive endpoints, or marked-divisor weights. -/
theorem marked_from_external (D : Atlas S Ω ι γ β τ) {X w : ℕ} {s : ℤ} {P J R : ℝ}
    (hΩ : ∀ x ∈ Ω, (∏ i, x i) ∈ Icc 1 X)
    (hw : 1 < w) (hwX : w ≤ X) (hs : 0 < s.natAbs) (hsw : s.natAbs ≤ w)
    (hP : 2 ≤ P) (hp : P^2 ≤ w)
    (hlog : (1 + Real.log X)^((Fintype.card κ + 1)^2) ≤ J)
    (hamp : Real.log ((X + s.natAbs : ℕ):ℝ) + 8 * (1 + 4 * Real.log w) ≤ J)
    (hδ : displacement w (X*s.natAbs) ≤ 1/P)
    (G : ∀ u, ((D.cut u).chart (fun _ h => (mem_Icc.mp (hΩ _ h)).1)).Geometry s X w)
    (A : ∀ u, Chart.External (G u) P)
    (hT : (D.index.card : ℝ) ≤ J) (hA : ∀ u ∈ D.index, (A u).Precision J)
    (hR : 0 < R) (hPR : J^6 * R ≤ P) :
    ∑ b, |∑ x : ↥Ω, (mangoldt s (∏ i, x.val i) - integerWeight s (∏ i, x.val i)) *
      D.K x.val b| ≤ 15 * X / R := by
  have hB : D.above w := by
    intro u _ i q hq
    have h : (D.label u).bands = fun i => dyadicBand (G u).Y ((G u).j i) := (G u).band
    rw [h] at hq
    exact band_lower hq ((G u).above i)
  have hH := Scale.of_logs hw (by linarith : 0 < P) hlog hamp hδ
  have hδ' := hδ.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hP)
  exact marked_saving D hΩ hB hw.le hwX hs hsw hδ' (fun u => (A u).inputs)
    hH hp hT (fun u hu => (A u).bounds (hA u hu) hw) hR hPR

end BeyondBox.MarkedComparison
