module

public import BeyondBox.DivisorProfile.Reconstruct

/-!
# Passing the tail estimate to a limiting law
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

section

theorem lt_stopBand_pow (b X : ℝ) : (Real.log X)^b < (2 : ℝ)^stopBand b X := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊(Real.log X)^b⌋₊
  have h' : ⌊(Real.log X)^b⌋₊ + 1 ≤ 2^stopBand b X := h
  refine (Nat.lt_floor_add_one _).trans_le ?_
  exact_mod_cast h'

theorem stopBand_atTop {b : ℝ} (hb : 0 < b) : Tendsto (stopBand b) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [((tendsto_rpow_atTop hb).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop ((2:ℝ)^k))] with X hX
  by_contra! h
  exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le).trans hX))
    (lt_stopBand_pow b X)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℝ → Ω → ℕ} {r : ℕ} {b : ℝ} {G : Ω → ℝ → ℂ}

/-- Compact-frequency agreement in probability. -/
def LowAgreement (μ : Measure Ω) (n : ℝ → Ω → ℕ) (r : ℕ) (G : Ω → ℝ → ℂ) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℝ in atTop, μ.real {ω | ∃ t, |t| ≤ 2^k ∧ ε < ‖divFT r X (n X ω) t - G ω t‖} ≤ δ

theorem compare_block {F H : ℝ → ℂ} (hF : Continuous F) (hH : Continuous H)
    {m k : ℕ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ t, |t| ≤ 2^m → ‖F t - H t‖ ≤ d) :
    ∑ j ∈ Ico k m, bandNorm j H ≤
      (∑ j ∈ Ico k m, bandNorm j F) + ((m:ℝ)+1) * (2 * 2^m * d) := by
  calc
    _ ≤ ∑ j ∈ Ico k m, (bandNorm j F + 2 * 2^m * d) := by
      apply sum_le_sum
      intro j hj
      have hj' : (2:ℝ)^(j+1) ≤ 2^m :=
        pow_le_pow_right₀ (by norm_num) (mem_Ico.mp hj).2
      apply ciSup_le
      intro x
      have ha := norm_band_sub_le j hF hH (fun t ht => h t (ht.trans hj')) x
      rw [norm_sub_rev] at ha
      have hb : 2 * (2:ℝ)^(j+1) * d ≤ 2 * 2^m * d := by gcongr
      exact (norm_le_norm_sub_add _ (band j F x)).trans
        ((add_le_add (ha.trans hb) (norm_band_le_bandNorm _ hF x)).trans (add_comm _ _).le)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico]
      have hm : (↑(m-k):ℝ) ≤ (m:ℝ) + 1 := by exact_mod_cast (by omega : m-k ≤ m+1)
      gcongr

theorem sum_band_mono (F : ℝ → ℂ) {k m s : ℕ} (h : m ≤ s) :
    (∑ j ∈ Ico k m, bandNorm j F) ≤ ∑ j ∈ Ico k s, bandNorm j F :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl h) fun j _ _ => bandNorm_nonneg j F

theorem outer_iUnion_le {s : ℕ → Set Ω} (hs : Monotone s) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ m, μ.real (s m) ≤ δ) : μ.real (⋃ m, s m) ≤ δ := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hδ).1
  rw [hs.measure_iUnion]
  exact iSup_le fun m => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hδ).2 (h m)

theorem transfer_good (hb : 0 < b) (ht : BandTail μ n r b)
    (ha : LowAgreement μ n r G) (hG : ∀ ω, Continuous (G ω))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, μ.real {ω | ¬ Good k ε (G ω)} ≤ δ := by
  filter_upwards [ht (ε/2) (by positivity) (δ/2) (by positivity)] with k hk
  let A (m : ℕ) := {ω | ε < ∑ j ∈ Ico k m, bandNorm j (G ω)}
  have he : {ω | ¬ Good k ε (G ω)} = ⋃ m, A m := by
    ext ω
    simp [Good, A]
  rw [he]
  have hm : Monotone A := fun _ _ huv _ hw => lt_of_lt_of_le hw (sum_band_mono _ huv)
  apply outer_iUnion_le hm hδ.le
  intro m
  let d := (ε/2) / (((m:ℝ)+1) * (2 * 2^m))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨X,hX,hX',hXm⟩ := (hk.and ((ha m d hd (δ/2) (by positivity)).and
    ((stopBand_atTop hb).eventually (eventually_ge_atTop m)))).exists
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hX hX').trans (by linarith)))
  intro ω hw
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hn
  have h₁ := compare_block (k := k) (continuous_divFT r X (n X ω)) (hG ω) hd.le hn.2
  have h₂ := (sum_band_mono (k := k) (divFT r X (n X ω)) hXm).trans hn.1
  have heq : ((m:ℝ)+1) * (2 * 2^m * d) = ε/2 := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by positivity)
  rw [heq] at h₁
  exact (not_lt_of_ge (h₁.trans (by linarith))) hw

theorem summable_ae (hb : 0 < b) (ht : BandTail μ n r b)
    (ha : LowAgreement μ n r G) (hG : ∀ ω, Continuous (G ω)) :
    ∀ᵐ ω ∂μ, Summable (fun j => bandNorm j (G ω)) := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) measureReal_nonneg
  rw [zero_add]
  obtain ⟨k, hk⟩ := (transfer_good hb ht ha hG (show (0 : ℝ) < 1 by norm_num) hδ).exists
  refine (measureReal_mono ?_).trans hk
  intro ω hw hg
  exact hw hg.summable

end

/-! ## Probability estimates with simultaneous uniform quantifiers -/

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def Risk (μ : Measure Ω) (δ : ℝ) (p : Ω → Prop) :=
  μ.real {ω | ¬ p ω} ≤ δ

variable {δ d : ℝ} {p q : Ω → Prop}

theorem Risk.mono (h : Risk μ δ p) (h' : ∀ ω, p ω → q ω) : Risk μ δ q :=
  (measureReal_mono (μ := μ) (s₁ := {ω | ¬ q ω}) (s₂ := {ω | ¬ p ω}) fun ω hw hp => hw (h' ω hp)).trans h

theorem Risk.and (h : Risk μ δ p) (h' : Risk μ d q) :
    Risk μ (δ+d) (fun ω => p ω ∧ q ω) := by
  unfold Risk at *
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add h h'))
  intro ω hw
  exact not_and_or.mp hw

omit [IsFiniteMeasure μ] in
theorem Risk.enlarge (h : Risk μ δ p) (h' : δ ≤ d) : Risk μ d p := le_trans h h'

theorem Risk.and_ae (h : Risk μ δ p) (h' : ∀ᵐ ω ∂μ, q ω) :
    Risk μ δ (fun ω => p ω ∧ q ω) := by
  have hq : Risk μ 0 q := by
    unfold Risk
    rw [measureReal_def, ae_iff.mp h', ENNReal.toReal_zero]
  simpa only [add_zero] using h.and hq

def InProb (μ : Measure Ω) (Z : ℝ → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℝ in atTop, Risk μ δ (fun ω => |Z X ω - Y ω| ≤ ε)

def LawLimit (μ : Measure Ω) (Z : ℝ → Ω → ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ a, ContinuousAt H a → Tendsto (fun X => μ.real {ω | Z X ω ≤ a}) atTop (𝓝 (H a))

theorem InProb.lawLimit {Z : ℝ → Ω → ℝ} {Y : Ω → ℝ} (h : InProb μ Z Y) :
    LawLimit μ Z (fun a => μ.real {ω | Y ω ≤ a}) := by
  intro a ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c,hc,hc'⟩ := Metric.continuousAt_iff.mp ha (ε/2) (by positivity)
  have hc₁ := hc' (x := a-c/2) (by rw [Real.dist_eq]; rw [sub_right_comm, sub_self,
    zero_sub, abs_neg, abs_of_pos (by positivity : 0 < c / 2)]; linarith)
  have hc₂ := hc' (x := a+c/2) (by rw [Real.dist_eq, add_sub_cancel_left,
    abs_of_pos (by positivity : 0 < c / 2)]; linarith)
  rw [Real.dist_eq, abs_lt] at hc₁ hc₂
  filter_upwards [h (c/2) (by positivity) (ε/2) (by positivity)] with X hX
  have hu : μ.real {ω | Z X ω ≤ a} ≤ μ.real {ω | Y ω ≤ a+c/2} + ε/2 := by
    refine (measureReal_mono ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl hX))
    intro ω hw
    exact or_iff_not_imp_right.mpr fun h' => by
      have he := abs_le.mp (not_not.mp h')
      change Z X ω ≤ a at hw
      change Y ω ≤ a+c/2
      linarith
  have hl : μ.real {ω | Y ω ≤ a-c/2} ≤ μ.real {ω | Z X ω ≤ a} + ε/2 := by
    refine (measureReal_mono ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl hX))
    intro ω hw
    exact or_iff_not_imp_right.mpr fun h' => by
      have he := abs_le.mp (not_not.mp h')
      change Y ω ≤ a-c/2 at hw
      change Z X ω ≤ a
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end BeyondBox.DivisorProfile
