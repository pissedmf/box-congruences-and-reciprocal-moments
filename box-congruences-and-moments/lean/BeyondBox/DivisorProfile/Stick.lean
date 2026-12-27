module

public import BeyondBox.DivisorProfile.Density

/-!
# Density recursion for ternary stick breaking
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

section

/-- The rescaled tail law is translated by the first of three equiprobable digits. -/
def TernaryStep (ν ν' : Measure ℝ) (u : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b →
    ν.real (Set.Ioc a b) =
      (ν'.real (Set.Ioc ((a+(1-u))/u) ((b+(1-u))/u)) +
       ν'.real (Set.Ioc (a/u) (b/u)) +
       ν'.real (Set.Ioc ((a-(1-u))/u) ((b-(1-u))/u))) / 3

theorem oriented_step {ν ν' : Measure ℝ} {u : ℝ} (hu : 0 < u)
    {f g : ℝ → ℝ} (hf : ContinuousDensity ν f) (hg : ContinuousDensity ν' g)
    (hs : TernaryStep ν ν' u) (a b : ℝ) :
    (∫ t in a..b, f t) =
      ((∫ t in (a+(1-u))/u..(b+(1-u))/u, g t) +
       (∫ t in a/u..b/u, g t) +
       (∫ t in (a-(1-u))/u..(b-(1-u))/u, g t)) / 3 := by
  have h (x y : ℝ) (hxy : x ≤ y) :
      (∫ t in x..y, f t) =
      ((∫ t in (x+(1-u))/u..(y+(1-u))/u, g t) +
       (∫ t in x/u..y/u, g t) +
       (∫ t in (x-(1-u))/u..(y-(1-u))/u, g t)) / 3 := by
    rw [intervalIntegral.integral_of_le hxy, ← hf.mass,
      intervalIntegral.integral_of_le (div_le_div_of_nonneg_right
        (add_le_add_left hxy (1-u)) hu.le),
      intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hxy hu.le),
      intervalIntegral.integral_of_le (div_le_div_of_nonneg_right
        (sub_le_sub_right hxy (1-u)) hu.le), ← hg.mass, ← hg.mass, ← hg.mass]
    exact hs x y hxy
  rcases le_total a b with hab|hba
  · exact h a b hab
  · rw [intervalIntegral.integral_symm, h b a hba,
      intervalIntegral.integral_symm ((b+(1-u))/u),
      intervalIntegral.integral_symm (b/u),
      intervalIntegral.integral_symm ((b-(1-u))/u)]
    ring

theorem density_step_zero {ν ν' : Measure ℝ} {u : ℝ} (hu : 0 < u)
    {f g : ℝ → ℝ} (hf : ContinuousDensity ν f) (hg : ContinuousDensity ν' g)
    (hs : TernaryStep ν ν' u) :
    f 0 = (g ((1-u)/u) + g 0 + g (-(1-u)/u)) / (3*u) := by
  have hd (G : ℝ → ℝ) (hG : Continuous G) (a b : ℝ) :
      HasDerivAt (fun x => ∫ t in a..x, G t) (G b) b :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have ht (c : ℝ) : HasDerivAt (fun x => ∫ t in (0+c)/u..(x+c)/u, g t)
      (g ((0+c)/u) * (1/u)) 0 :=
    by
      let Q := (fun x : ℝ => (x+c)/u)
      have hQ : HasDerivAt Q (1/u) 0 :=
        ((hasDerivAt_id' (0:ℝ)).add_const c).div_const u
      exact (hd _ hg.cont ((0+c)/u) (Q 0)).comp 0 hQ
  have h₁ := ((ht (1-u)).add (ht 0) |>.add (ht (-(1-u)))).div_const 3
  have h₂ := hd _ hf.cont 0 0
  have he : (fun x => ∫ t in (0:ℝ)..x, f t) =
      (fun x => ((∫ t in (0+(1-u))/u..(x+(1-u))/u, g t) +
       (∫ t in (0+0)/u..(x+0)/u, g t) +
       (∫ t in (0+ -(1-u))/u..(x+ -(1-u))/u, g t)) / 3) := by
    funext x
    simpa only [add_zero, sub_eq_add_neg] using oriented_step hu hf hg hs 0 x
  rw [he] at h₂
  rw [h₂.unique h₁]
  simp only [zero_add, zero_div]
  ring

end

/-! ## Strict positivity by stationarity of the zero event -/

section

def unitUniform : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance unitUniform_prob : IsProbabilityMeasure unitUniform := by
  constructor
  rw [unitUniform, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

theorem agrees_if_sub_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) (he : μ A = μ B)
    (h : ∀ᵐ ω ∂μ, ω ∈ B → ω ∈ A) : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B := by
  have hu : A ∪ B =ᵐ[μ] A := by
    filter_upwards [h] with ω hw
    exact ⟨fun h' => h'.elim id hw, Or.inl⟩
  have hz : μ (A \ B) = 0 := by
    rw [← measureReal_eq_zero_iff]
    rw [measureReal_sdiff' hB, measureReal_congr hu, measureReal_def, measureReal_def, he,
      sub_self]
  rw [ae_iff]
  exact measure_mono_null (fun _ hw => Classical.not_imp.mp hw) hz

theorem all_zero_of_uniform {g : ℝ → ℝ} (hc : Continuous g) (h0 : g 0 = 0)
    (h : ∀ᵐ u ∂unitUniform, g ((1-u)/u) = 0 ∧ g (-(1-u)/u) = 0) :
    g = fun _ => 0 := by
  have hf : ∀ u ∈ Set.Ioo (0:ℝ) 1, g ((1-u)/u) = 0 ∧ g (-(1-u)/u) = 0 := by
    have ha : ContinuousOn (fun u : ℝ => g ((1-u)/u)) (Set.Ioo 0 1) :=
      hc.comp_continuousOn ((continuousOn_const.sub continuousOn_id).div continuousOn_id
        fun _ hu => hu.1.ne')
    have hb : ContinuousOn (fun u : ℝ => g (-(1-u)/u)) (Set.Ioo 0 1) :=
      hc.comp_continuousOn ((continuousOn_const.sub continuousOn_id).neg.div continuousOn_id
        fun _ hu => hu.1.ne')
    have ha' : Set.EqOn (fun u : ℝ => g ((1-u)/u)) (fun _ => 0) (Set.Ioo 0 1) :=
      Measure.eqOn_Ioo_of_ae_eq volume (h.mono fun _ hw => hw.1) ha continuousOn_const
    have hb' : Set.EqOn (fun u : ℝ => g (-(1-u)/u)) (fun _ => 0) (Set.Ioo 0 1) :=
      Measure.eqOn_Ioo_of_ae_eq volume (h.mono fun _ hw => hw.2) hb continuousOn_const
    exact fun _ hu => ⟨ha' hu,hb' hu⟩
  have hp (x : ℝ) (hx : 0 < x) : g x = 0 ∧ g (-x) = 0 := by
    have hx' : 0 < 1+x := by linarith
    have hu : 1/(1+x) ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨by positivity, (div_lt_iff₀ hx').mpr (by linarith)⟩
    have he : (1 - 1/(1+x))/(1/(1+x)) = x := by field_simp; ring
    simpa only [neg_div, he] using hf _ hu
  funext x
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simpa only [neg_neg] using (hp (-x) (neg_pos.mpr hx)).2
  · exact hx.symm ▸ h0
  · exact (hp x hx).1

/-- No ergodic zero-one law is needed. Equal masses and inclusion force the two
zero events to agree, contradicting a nonzero tail density on any zero fibre. -/
theorem stationary_positive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Ω × ℝ → Ω)
    (hS : MeasurePreserving S (μ.prod unitUniform) μ)
    (ν : Ω → Measure ℝ) (f : Ω → ℝ → ℝ) (hm : Measurable (fun ω => f ω 0))
    (hf : ∀ᵐ ω ∂μ, ContinuousDensity (ν ω) (f ω) ∧ ∫ x, f ω x = 1)
    (ht : ∀ᵐ p ∂μ.prod unitUniform, TernaryStep (ν (S p)) (ν p.1) p.2) :
    ∀ᵐ ω ∂μ, 0 < f ω 0 := by
  let Z := {ω | f ω 0 = 0}
  have hz : MeasurableSet Z := measurableSet_eq_fun hm measurable_const
  have hfst : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) (μ.prod unitUniform) μ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Ω × ℝ → ℝ) (μ.prod unitUniform) unitUniform :=
    measurePreserving_snd
  have hu : ∀ᵐ p ∂μ.prod unitUniform, p.2 ∈ Set.Ioo (0:ℝ) 1 :=
    hsnd.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
  have hstep : ∀ᵐ p ∂μ.prod unitUniform, S p ∈ Z →
      p.1 ∈ Z ∧ f p.1 ((1-p.2)/p.2) = 0 ∧ f p.1 (-(1-p.2)/p.2) = 0 := by
    filter_upwards [ht, hfst.quasiMeasurePreserving.ae hf, hS.quasiMeasurePreserving.ae hf,
      hu] with p hp hp' hp'' hu'
    intro hz'
    change f (S p) 0 = 0 at hz'
    rw [density_step_zero hu'.1 hp''.1 hp'.1 hp, div_eq_zero_iff] at hz'
    have he := hz'.resolve_right (mul_ne_zero (by norm_num) hu'.1.ne')
    have hnn := hp'.1.nonneg
    change f p.1 0 = 0 ∧ _
    have h₀ := hnn 0
    have hpos := hnn ((1-p.2)/p.2)
    have hneg := hnn (-(1-p.2)/p.2)
    constructor
    · linarith
    constructor <;> linarith
  have ha : ∀ᵐ p ∂μ.prod unitUniform, p.1 ∈ Z → S p ∈ Z := by
    apply agrees_if_sub_event (A := Prod.fst ⁻¹' Z) (B := S ⁻¹' Z) (hS.measurable hz)
    · rw [hfst.measure_preimage hz.nullMeasurableSet, hS.measure_preimage hz.nullMeasurableSet]
    · exact hstep.mono fun _ h h' => (h h').1
  filter_upwards [Measure.ae_ae_of_ae_prod (ha.and hstep), hf] with ω hω hω'
  exact lt_of_le_of_ne (hω'.1.nonneg 0) fun he => by
    have hg := all_zero_of_uniform hω'.1.cont he.symm
      (hω.mono fun _ h => (h.2 (h.1 he.symm)).2)
    have hi := hω'.2
    simp [hg] at hi

end

end BeyondBox.DivisorProfile
