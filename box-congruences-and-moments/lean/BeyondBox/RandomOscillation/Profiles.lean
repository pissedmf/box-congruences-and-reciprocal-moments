module

public import BeyondBox.RandomOscillation.Scale
public import BeyondBox.RandomOscillation.Cover
public import BeyondBox.RandomOscillation.Expansion
public import BeyondBox.ProductDensity.Bands

/-!
# The profile integral and the dyadic even-moment conclusion
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

/-- Frequency vectors on one band, with product Lebesgue measure. -/
abbrev bandMeasure (m : ℕ) (R : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ => volume.restrict (freq R))

lemma ae_bandMeasure (m : ℕ) (R : ℝ) :
    ∀ᵐ ξ ∂bandMeasure m R, ∀ i, ξ i ∈ freq R :=
  eventually_all.mpr fun _ =>
    Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem (measurableSet_freq _))

lemma bandMeasure_real_le {m : ℕ} {s : Set (Fin m → ℝ)} (R : ℝ) (hs : volume s ≠ ⊤) :
    (bandMeasure m R).real s ≤ volume.real s := by
  unfold bandMeasure
  rw [← Measure.restrict_pi_pi]
  exact ENNReal.toReal_mono hs (Measure.restrict_le_self _)

namespace Rates

variable {m : ℕ} {p h b ρ M Δ χ C K R : ℝ} (r : Rates m p h b ρ M Δ χ)

/-- The volume input and the envelope concern the same profiles. `Q` is
the sum of the codimensions over all columns. -/
def Covered (C K R : ℝ) (F : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (A : ι → Set (Fin m → ℝ)) (Q : ι → ℝ),
    (s.card : ℝ) ≤ K * (1+(r.blocks R : ℝ))^m ∧
    (∀ i ∈ s, 0 ≤ Q i ∧ volume (A i) ≠ ⊤ ∧ volume.real (A i) ≤ K * exp (r.a * Q i)) ∧
    ∀ ξ : Fin m → ℝ, (∀ i, ξ i ∈ freq R) →
      ∃ j ∈ s, ξ ∈ A j ∧ F ξ ≤ r.envelope C (r.blocks R) (Q j)

lemma covered_integral {F : (Fin m → ℝ) → ℝ} (hK : 0 ≤ K) (hF : ∀ ξ, 0 ≤ F ξ)
    (hc : r.Covered C K R F) :
    (∫ ξ, F ξ ^ p ∂bandMeasure m R) ≤
      (K * (1 + (r.blocks R : ℝ))^m) *
        (K * exp ((1 + m*log C - (12*r.a+4)*r.N (r.blocks R))*p)) := by
  obtain ⟨ι,s,A,Q,hcard,hvol,hprofile⟩ := hc
  let c (i : ι) := r.envelope C (r.blocks R) (Q i) ^ p
  let b' := K * exp ((1 + m*log C - (12*r.a+4)*r.N (r.blocks R))*p)
  have hw (i : ι) (hi : i ∈ s) : (bandMeasure m R).real (A i) * c i ≤ b' := by
    obtain ⟨h0,ht,hv⟩ := hvol i hi
    exact r.volume_absorption hK h0 ((bandMeasure_real_le R ht).trans hv)
  have hmaj : ∀ᵐ ξ ∂bandMeasure m R,
      F ξ ^ p ≤ 0 ∨ ∃ i ∈ s, ξ ∈ A i ∧ F ξ ^ p ≤ c i := by
    filter_upwards [ae_bandMeasure m R] with ξ hξ
    obtain ⟨i,hi,hA,hb⟩ := hprofile ξ hξ
    exact Or.inr ⟨i,hi,hA, rpow_le_rpow (hF ξ) hb (zero_le_one.trans r.p_one)⟩
  have h := integral_le_cover s A c le_rfl (fun ξ => rpow_nonneg (hF ξ) p)
    (fun _ => rpow_nonneg (exp_pos _).le p) hw hmaj
  rw [mul_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right hcard (mul_nonneg hK (exp_pos _).le))

/-- Arbitrary real radii. At `p=1` this controls the single band moment.
Using conjugate exponents on the two separate constructions gives the
input to the scaled-sum estimate. -/
theorem eventually_Lp {F : (Fin m → ℝ) → ℝ} (hK : 0 ≤ K) (hF : ∀ ξ, 0 ≤ F ξ)
    (hc : ∀ᶠ R : ℝ in atTop, r.Covered C K R F) :
    ∀ᶠ R : ℝ in atTop, (∫ ξ, F ξ ^ p ∂bandMeasure m R) ≤ R^(-12*p) := by
  filter_upwards [hc, r.eventually_total C K] with R h hR
  exact (r.covered_integral hK hF h).trans hR

end Rates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {ν : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (ν ω)]

theorem integrable_band_moment (hm : Measurable (Function.uncurry fun ω => hat (ν ω)))
    (n : ℕ) (x : ℝ) : Integrable (fun ω => ‖band (ν ω) n x‖ ^ m) μ := by
  let v := volume.restrict (freq (2^n))
  have ht : Measurable fun p : Ω × ℝ => wave (x*p.2) * hat (ν p.1) p.2 :=
    (continuous_wave.measurable.comp (measurable_const.mul measurable_snd)).mul hm
  have hb : Measurable fun ω => band (ν ω) n x :=
    ht.stronglyMeasurable.integral_prod_right'.measurable
  refine Integrable.of_bound (hb.norm.pow_const m).aestronglyMeasurable
    (v.real Set.univ ^ m) (Eventually.of_forall ?_)
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h' := norm_integral_le_of_norm_le_const (μ := v)
    (f := fun t => wave (x*t) * hat (ν ω) t) (C := 1)
    (Eventually.of_forall fun t => by simpa [norm_mul] using norm_hat_le (ν ω) t)
  rw [one_mul] at h'
  exact h'

/-- The real band moment is uniformly small for all sufficiently large dyadic
radii under any fixed conditional law satisfying the integrated profile bound. -/
theorem eventually_band_moment (hm : Even m)
    (hf : Measurable (Function.uncurry fun ω => hat (ν ω)))
    (hG : ∀ᶠ R : ℝ in atTop,
      (∫ ξ, G μ (fun ω => hat (ν ω)) ξ ^ (1 : ℝ) ∂bandMeasure m R) ≤
        R ^ (-12 * (1 : ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (∫ ω, ‖band (ν ω) n x‖ ^ m ∂μ) ≤
      ((2:ℝ)^n)⁻¹ ^ 8 := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually hG]
    with n h
  intro x
  have hφ : Measurable fun t : ℝ => wave (x*t) :=
    continuous_wave.measurable.comp (measurable_const.mul measurable_id)
  have hi := moment_le_integral_G (μ := μ) (ν := volume.restrict (freq (2^n)))
    (f := fun ω => hat (ν ω)) hm hφ (fun _ => norm_wave _) hf
    (fun ω => norm_hat_le (ν ω)) (fun ω => band_im (ν ω) n x)
  simp only [rpow_one, mul_one] at h
  refine hi.trans (h.trans ?_)
  have hR : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ((2:ℝ)^n) ^ (-((8:ℕ):ℝ)) := rpow_le_rpow_of_exponent_le hR (by norm_num)
    _ = _ := by rw [rpow_neg (by positivity), rpow_natCast, inv_pow]

end BeyondBox.RandomOscillation
