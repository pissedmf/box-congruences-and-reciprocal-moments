module

public import BeyondBox.DivisorBoundary.Fluctuation

/-!
# A single divisor excludes tightness at the critical exponent
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorBoundary

open BeyondBox.DivisorProfile

def normalized (r : ℕ) (w X : ℝ) (n : ℕ) (x : ℝ) :=
  (↑(countDiv r X n (Set.Ioc x (x+w))) : ℝ) / (n^r).divisors.card / w

def windowPeak (r : ℕ) (w X : ℝ) (n : ℕ) := ⨆ x, normalized r w X n x

theorem count_bounds (r : ℕ) (X : ℝ) {n : ℕ} (hn : 0 < n) (s : Set ℝ) :
    countDiv r X n s ≤ (n^r).divisors.card ∧
    (divPos r X n 1 ∈ s → 0 < countDiv r X n s) := by
  unfold countDiv
  exact ⟨card_filter_le _ _, fun hs =>
    card_pos.mpr ⟨1, mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (pow_ne_zero _ hn.ne'),hs⟩⟩⟩

theorem atom_lower_bound {r n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) (X : ℝ) :
    (w * (n^r).divisors.card)⁻¹ ≤ windowPeak r w X n := by
  let x := divPos r X n 1 - w
  have hh : BddAbove (Set.range (normalized r w X n)) := by
    refine ⟨((n^r).divisors.card:ℝ)/(n^r).divisors.card / w, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (count_bounds r X hn _).1) (Nat.cast_nonneg _)) hw.le
  refine le_trans ?_ (le_ciSup hh x)
  have hc : 0 < countDiv r X n (Set.Ioc x (x+w)) := by
    apply (count_bounds r X hn _).2
    exact ⟨by unfold x; linarith, by unfold x; linarith⟩
  have hc' : (1:ℝ) ≤ countDiv r X n (Set.Ioc x (x+w)) := by exact_mod_cast hc
  unfold normalized
  rw [div_div, mul_comm _ w, ← one_div]
  exact div_le_div_of_nonneg_right hc' (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ} {r : ℕ} {V : Ω → ℕ → ℝ}

/-- Every fixed upper bound is exceeded with lower limiting probability
at least one half. Setting A = 0 gives the uncorrected critical width. -/
theorem large_peak (hu : UniformInteger μ n) (hr : 0 < r) (hEK : ErdosKac)
    (A : ℝ) {K p : ℝ} (hK : 0 < K) (hp : p < 1/2) :
    ∀ᶠ X in atTop, p < μ.real {ω | K < windowPeak r (width r A X) X (n X ω)} := by
  have h := (small_mass_probability hu hr hEK A (inv_pos.mpr hK)).eventually (lt_mem_nhds hp)
  filter_upwards [h,hu,eventually_gt_atTop (1:ℝ),ell_atTop.eventually (eventually_gt_atTop 0)]
    with X hX hU hx hL
  refine lt_of_lt_of_le hX (DivisorPoisson.measureReal_mono_ae ?_)
  filter_upwards [hU.2.1] with ω hω hw
  have hn : 0 < n X ω := (mem_Icc.mp hω).1
  have he : 0 < width r A X * ((n X ω)^r).divisors.card :=
    mul_pos (width_pos r A hx hL) (Nat.cast_pos.mpr (tau_pos _ hn))
  exact lt_of_lt_of_le ((lt_inv_comm₀ hK he).mpr hw)
    (atom_lower_bound hn (width_pos r A hx hL) X)

/-- Failure even of asymptotic upper tightness. -/
theorem fails_tightness (hu : UniformInteger μ n) (hr : 0 < r) (hEK : ErdosKac) (A : ℝ) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X in atTop,
      μ.real {ω | K < windowPeak r (width r A X) X (n X ω)} ≤ ε) := by
  intro h
  obtain ⟨K,hK,hK'⟩ := h (1/3) (by norm_num)
  obtain ⟨_,h₁,h₂⟩ := (hK'.and (large_peak hu hr hEK A hK (by norm_num : (1:ℝ)/3 < 1/2))).exists
  exact h₂.not_ge h₁

theorem critical_fails_tightness (hu : UniformInteger μ n) (hr : 2 ≤ r) (hEK : ErdosKac) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X in atTop, μ.real
      {ω | K < windowPeak r (scale (1+(entropy r-1)) X) X (n X ω)} ≤ ε) := by
  simpa only [width, Real.rpow_zero, mul_one, show 1+(entropy r-1) = entropy r by ring]
    using fails_tightness hu (r := r) (by omega) hEK 0

/-- The approximation in the combined paper uses half-open windows. -/
def CorrectedLaw (μ : Measure Ω) (n : ℝ → Ω → ℕ) (r : ℕ) (A : ℝ) (f : Ω → ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ X in atTop, Risk μ η
    (fun ω => ∀ x, |normalized r (width r A X) X (n X ω) x - f ω x| ≤ ε)

theorem no_corrected_law (hu : UniformInteger μ n) (hr : 2 ≤ r) (hEK : ErdosKac)
    (A : ℝ) {C c D : ℝ} (F : DivisorPoisson.Ford D) (H : DivisorPoisson.Harper C c)
    (hv : PDLaw μ V) (hm : Matched μ n V) :
    ¬ CorrectedLaw μ n r A (fun ω => density r (V ω)) := by
  intro hl
  obtain ⟨b,hb,ht⟩ := baseline_band F H hu hr
  have ha := (hv.coupled hm).low r hu
  obtain ⟨k,hk⟩ := (transfer_good (by linarith : 0 < b) ht ha
    (fun _ => continuous_transform _) (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < 1/8 by norm_num)).exists
  let K : ℝ := 2 + 2*2^k
  have hk' : Risk μ (1/8) (fun ω => Good k 1 (transform (digitLaw r (V ω)))) := hk
  obtain ⟨X,hX,hX'⟩ := ((large_peak hu (r := r) (by omega) hEK A
    (show 0 < K by unfold K; positivity) (show (1:ℝ)/3 < 1/2 by norm_num)).and
    (hl 1 (by norm_num) (1/8) (by norm_num))).exists
  have hh : Risk μ (1/8 + 1/8) (fun ω => windowPeak r (width r A X) X (n X ω) ≤ K) := by
    refine (hk'.and hX').mono ?_
    rintro ω ⟨hg,hw⟩
    apply ciSup_le
    intro x
    have hpx : density r (V ω) x ≤ 1 + 2*2^k :=
      (le_abs_self _).trans (hg.profile_le (continuous_transform _) (norm_transform_le _) x)
    unfold K
    linarith [(abs_le.mp (hw x)).2]
  simp only [Risk, not_le] at hh
  linarith

theorem no_critical_local_law (hu : UniformInteger μ n) (hr : 2 ≤ r) (hEK : ErdosKac)
    {C c D : ℝ} (F : DivisorPoisson.Ford D) (H : DivisorPoisson.Harper C c)
    (hv : PDLaw μ V) (hm : Matched μ n V) :
    ¬ LocalLaw μ n r (entropy r-1) (fun ω => density r (V ω)) := by
  intro h
  apply no_corrected_law hu hr hEK 0 F H hv hm
  intro ε hε η hη
  filter_upwards [h ε hε η hη] with X hX
  rw [show 1+(entropy r-1) = entropy r by ring] at hX
  simp only [width, Real.rpow_zero, mul_one]
  exact hX.mono fun _ hw x => hw x _ measurableSet_Ioc Set.Ioo_subset_Ioc_self
    Set.Ioc_subset_Icc_self


end BeyondBox.DivisorBoundary
