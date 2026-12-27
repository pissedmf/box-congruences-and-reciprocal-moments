module

public import BeyondBox.BilliardLaw.Iterated

/-!
# The logarithmic lower envelope and prediction (13)
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open BeyondBox.DoublePell

def threshold (p : ℝ) (N : ℕ) : ℝ :=
  (log (log N)) ^ (2 - p) / (N * (log N) ^ (1 - 2*c))

theorem threshold_eq (p : ℝ) (N : ℕ) : threshold p N = logGauge p N / N := by
  unfold threshold logGauge
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem threshold_zero (N : ℕ) :
    threshold 0 N = (log (log N)) ^ 2 / (N * (log N) ^ (1 - 2*c)) := by
  unfold threshold
  norm_num

/-- The two iterated-log thresholds hold on a single conull set. -/
theorem iterated_logs (hF : FordUpper) (hT : Tables) :
    ∀ᵐ α : ℝ, 0 < α →
      (∃ᶠ N : ℕ in atTop,
        δ α N ≤ (log (log N)) ^ 2 / (N * (log N) ^ (1 - 2*c))) ∧
      (∀ ε : ℝ, 0 < ε → {N : ℕ | δ α N ≤ threshold ε N}.Finite) := by
  filter_upwards [all_powers hF hT] with α h hα
  obtain ⟨h₀,h₁⟩ := h hα
  constructor
  · unfold smallGapIO at h₀
    simpa only [← threshold_eq,threshold_zero] using h₀
  · intro ε hε
    have he := h₁ ε hε
    unfold smallGapIO at he
    obtain ⟨K,hK⟩ := eventually_atTop.mp (not_frequently.mp he)
    refine (Set.finite_Iio K).subset fun n hn => lt_of_not_ge fun hnk => hK n hnk ?_
    rwa [← threshold_eq]

theorem ratio_prediction {α ε : ℝ} {N : ℕ} (hα : 0 < α) (hi : Irrational α)
    (hN : 2 ≤ N) (hl : 1 < log N) (h : logRatio α N ≤ 2*c - 1 + ε) :
    δ α N ≤ (log N) ^ (2*c + ε) / (N * log N) := by
  have hn : (0 : ℝ) < N := by positivity
  have hh : 0 < log N := by linarith
  have hd := δ_pos hα hi hN
  rw [logRatio,div_le_iff₀ (log_pos hl)] at h
  rw [le_div_iff₀ (by positivity), ← log_le_log_iff (by positivity) (by positivity),
    log_rpow hh, ← mul_assoc, mul_comm (δ α N), log_mul (by positivity) hh.ne']
  linarith

theorem prediction13 (hF : FordUpper) (hT : Tables) :
    ∀ᵐ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ N : ℕ in atTop, δ α N ≤ (log N) ^ (2*c + ε) / (N * log N) := by
  filter_upwards [ae_irrational, all_powers hF hT] with α hi h hα ε hε
  exact ((ratio_upper hα hi (h hα).1 hε).and_eventually ((eventually_ge_atTop 2).and
    (nat_log_tendsto.eventually_gt_atTop 1))).mono fun _ h' =>
      ratio_prediction hα hi h'.2.1 h'.2.2 h'.1


theorem gap_antitone {α : ℝ} (ha : 0 < α) (hi : Irrational α)
    {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) : δ α M ≤ δ α N := by
  have h := first_spec ha hi N
  have h' := first_spec ha hi M
  have hs : first α N ⊆ first α M := fun _ hx =>
    h'.mem_of_cover (h.level hx) (h.card.le.trans hNM) (fun {_} hy hxy => h.down hx hy hxy)
  obtain ⟨x,y,hx,hy,hne,he⟩ := δ_pair ha hi hN
  exact (δ_le (hs hx) (hs hy) hne).trans he.ge

/-- Prediction (13) in the convention where N counts gaps. -/
theorem prediction13_gaps (hF : FordUpper) (hT : Tables) :
    ∀ᵐ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ N : ℕ in atTop, δ α (N+1) ≤ (log N) ^ (2*c + ε) / (N * log N) := by
  filter_upwards [ae_irrational, prediction13 hF hT] with α hi h hα ε hε
  exact ((h hα ε hε).and_eventually (eventually_ge_atTop 2)).mono fun N h' =>
    (gap_antitone hα hi h'.2 (Nat.le_succ N)).trans h'.1
end BeyondBox.BilliardLaw
