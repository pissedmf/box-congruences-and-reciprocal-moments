module

public import BeyondBox.DivisorProfile.Transfer
public import BeyondBox.DivisorProfile.Mass

/-!
# Choice of smoothing exponent and decay past the last dyadic band
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology Finset
open scoped Classical

namespace BeyondBox.DivisorProfile

section

def scale (a X : ℝ) := (Real.log X)^(-a)

theorem scale_pos (a : ℝ) {X : ℝ} (hX : 1 < X) : 0 < scale a X :=
  Real.rpow_pos_of_pos (Real.log_pos hX) _

theorem scale_zero {a : ℝ} (ha : 0 < a) : Tendsto (scale a) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp Real.tendsto_log_atTop

theorem scale_ratio {a c : ℝ} (hac : a < c) :
    Tendsto (fun X => scale c X / scale a X) atTop (𝓝 0) := by
  refine (scale_zero (sub_pos.mpr hac)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  unfold scale
  rw [← Real.rpow_sub (Real.log_pos hX)]
  ring_nf

theorem scale_delta (δ : ℝ) {X : ℝ} (hX : 1 < X) :
    scale (1 + δ) X = scale δ X / Real.log X := by
  unfold scale
  rw [show -(1+δ) = -δ-1 by ring, Real.rpow_sub (Real.log_pos hX), Real.rpow_one]

theorem scale_one {X : ℝ} (hX : 1 < X) : scale 1 X = (Real.log X)⁻¹ := by
  rw [scale, Real.rpow_neg (Real.log_pos hX).le, Real.rpow_one]

theorem cutoff_error {b c : ℝ} (hcb : c < b) :
    ∃ q : ℕ, Tendsto
      (fun X => (scale c X)⁻¹ * moment q / (scale c X * (Real.log X)^b)^q)
      atTop (𝓝 0) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (c/(b-c))
  have h : 0 < (b-c)*(q:ℝ)-c := sub_pos.mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hcb)).mp hq)
  refine ⟨q, ?_⟩
  have hz := (scale_zero h).const_mul (moment q)
  rw [mul_zero] at hz
  refine hz.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hL := Real.log_pos hX
  unfold scale
  rw [← Real.rpow_add hL, ← Real.rpow_mul_natCast hL.le,
    Real.rpow_neg hL.le c, inv_inv, mul_comm _ (moment q), mul_div_assoc,
    ← Real.rpow_sub hL]
  ring_nf

end

/-! ## A uniform local approximation from two frequency estimates -/

section

/-- Simultaneous statement for every translate and every choice of endpoints. -/
def WindowApprox (r : ℕ) (X : ℝ) (n : ℕ) (w ε : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (x : ℝ) (s : Set ℝ), MeasurableSet s →
    Set.Ioo x (x+w) ⊆ s → s ⊆ Set.Icc x (x+w) →
      |(countDiv r X n s : ℝ) / (n^r).divisors.card / w - f x| ≤ ε

variable {Ω : Type*} [MeasurableSpace Ω]

def LocalLaw (μ : Measure Ω) (n : ℝ → Ω → ℕ) (r : ℕ) (δ : ℝ) (f : Ω → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop,
    Risk μ η (fun ω => WindowApprox r X (n X ω) (scale (1+δ) X) ε (f ω))

theorem deterministic_local {r n k m q : ℕ} {X ε l T w : ℝ} {G : ℝ → ℂ}
    (hn : 0 < n) (hε : 0 < ε) (hl : 0 < l) (hw : 2*l ≤ w) (hT : 0 < T)
    (hkm : k ≤ m) (hm : T ≤ 2^m) (hG : Continuous G) (hG' : ∀ t, ‖G t‖ ≤ 1)
    (ht : ∑ j ∈ Ico k m, bandNorm j (divFT r X n) ≤ ε)
    (hg : Good k ε G)
    (hd : ∀ t, |t| ≤ 2^k → ‖divFT r X n t - G t‖ ≤ ε / (2 * 2^k))
    (hf : l⁻¹ * moment q / (l*T)^q ≤ ε)
    (hs : cutSlope k * (w+l) ≤ ε) (hr : 2 * (l/w) * (ε + 2 * 2^k) ≤ ε) :
    WindowApprox r X n w (13*ε) (profile G) := by
  let ν := divisorMeasure r X n
  have : IsProbabilityMeasure ν := divisorMeasure_prob r X hn
  have hv : transform ν = divFT r X n := transform_divisorMeasure _ _ _
  rw [← hv] at ht hd
  intro x A hA ha hb
  rw [← divisorMeasure_real r X n hA]
  refine (window_estimate (ν := ν) hl hw ha hb (hg.profile_le hG hG' x)
    (show 0 ≤ 6*ε by positivity) ?_).trans (by linarith)
  intro y hy
  have hsl := (mul_le_mul_of_nonneg_left
    (show l ≤ w+l by linarith) (cutSlope_nonneg k)).trans hs
  have h₁ := uniform_local_compare ν hG hG' hkm hl ht hg hd hT hm q hy
  rw [mul_div_cancel₀ _ (show (2:ℝ) * 2^k ≠ 0 by positivity)] at h₁
  linarith

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℝ → Ω → ℕ} {r : ℕ}
    {b δ : ℝ} {G : Ω → ℝ → ℂ}

theorem localLaw_of_bands (hu : UniformInteger μ n) (hδ : 0 ≤ δ) (hb : 1+δ < b)
    (ht : BandTail μ n r b) (ha : LowAgreement μ n r G)
    (hG : ∀ ω, Continuous (G ω)) (hG' : ∀ ω t, ‖G ω t‖ ≤ 1) :
    LocalLaw μ n r δ (fun ω => profile (G ω)) := by
  intro ε hε η hη
  let e := ε/13
  let d := η/3
  have he : 0 < e := by unfold e; positivity
  have hd : 0 < d := by unfold d; positivity
  have hb' : 0 < b := by linarith
  obtain ⟨k,hk,hg⟩ := ((ht e he d hd).and (transfer_good hb' ht ha hG he hd)).exists
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  obtain ⟨q,hq⟩ := cutoff_error hcb
  have hs := ((scale_zero (show 0 < 1+δ by linarith)).add
    (scale_zero (show 0 < c by linarith))).const_mul (cutSlope k)
  rw [add_zero, mul_zero] at hs
  have hr := ((scale_ratio hc).const_mul (2:ℝ)).mul_const (e + 2 * 2^k)
  rw [mul_zero, zero_mul] at hr
  have hlow := ha k (e/(2*2^k)) (by positivity) d hd
  filter_upwards [eventually_gt_atTop (1:ℝ), hu, hk, hlow,
    (stopBand_atTop hb').eventually (eventually_ge_atTop k), hq.eventually (gt_mem_nhds he),
    hs.eventually (gt_mem_nhds he), hr.eventually (gt_mem_nhds he),
    (scale_ratio hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with X hX huX htX hdX hkX hqX hsX hrX hwX
  have hw : 2 * scale c X ≤ scale (1+δ) X := by
    have hw' := (div_lt_iff₀ (scale_pos (1+δ) hX)).mp hwX
    linarith
  have h1 : Risk μ d (fun ω => tailSum b X k (divFT r X (n X ω)) ≤ e) := by
    simpa [Risk] using htX
  have h2 : Risk μ d (fun ω => ∀ t, |t| ≤ 2^k →
      ‖divFT r X (n X ω) t - G ω t‖ ≤ e/(2 * 2^k)) := by
    simpa [Risk] using hdX
  have h3 : Risk μ d (fun ω => Good k e (G ω)) := hg
  refine ((((h1.and h2).and h3).and_ae huX.2.1).enlarge
    (show d+d+d ≤ η by unfold d; linarith)).mono ?_
  rintro ω ⟨⟨⟨htω,hdω⟩,hgω⟩,hn⟩
  have hn' : 0 < n X ω := (mem_Icc.mp hn).1
  have H := deterministic_local hn' he (scale_pos c hX) hw
    (Real.rpow_pos_of_pos (Real.log_pos hX) b) hkX (lt_stopBand_pow b X).le
    (hG ω) (hG' ω) htω hgω hdω (q := q) hqX.le hsX.le hrX.le
  rwa [show 13*e = ε by unfold e; ring] at H

end

end BeyondBox.DivisorProfile
