module

public import BeyondBox.DivisorProfile.PD
public import BeyondBox.DivisorProfile.Coupling

/-!
# The simplex and strict ranking of Poisson–Dirichlet weights
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

theorem unit_coordinates :
    ∀ᵐ U ∂iid unitUniform, ∀ i, U i ∈ Set.Ioo (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => unitUniform) i).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ioo)

theorem stick_bounds {U : ℕ → ℝ} (h : ∀ i, U i ∈ Set.Ioo (0:ℝ) 1) :
    (∀ i, 0 < stick U i) ∧ Summable (stick U) ∧ ∑' i, stick U i ≤ 1 := by
  have hp (n : ℕ) : 0 < ∏ i ∈ range n, U i := prod_pos fun i _ => (h i).1
  have hpos (i : ℕ) : 0 < stick U i := mul_pos (sub_pos.mpr (h i).2) (hp i)
  have ht (n : ℕ) : ∑ i ∈ range n, stick U i = 1 - ∏ i ∈ range n, U i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, prod_range_succ, stick]
      ring
  have hb (n : ℕ) : ∑ i ∈ range n, stick U i ≤ 1 := by rw [ht]; linarith [hp n]
  exact ⟨hpos, summable_of_sum_range_le (fun i => (hpos i).le) hb,
    Real.tsum_le_of_sum_range_le (fun i => (hpos i).le) hb⟩

theorem ae_eq_of_stationary {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure E} {S T : Ω → E}
    (hS : MeasurePreserving S μ ν) (hT : MeasurePreserving T μ ν) {f : E → ℝ}
    (hf : Measurable f) (hle : ∀ᵐ ω ∂μ, f (T ω) ≤ f (S ω)) :
    ∀ᵐ ω ∂μ, f (T ω) = f (S ω) := by
  have ha (q : ℚ) : ∀ᵐ ω ∂μ, (q:ℝ) < f (S ω) → (q:ℝ) < f (T ω) := by
    let A := f ⁻¹' Set.Ioi (q:ℝ)
    have hm : MeasurableSet A := hf measurableSet_Ioi
    apply agrees_if_sub_event (A := S ⁻¹' A) (B := T ⁻¹' A) (hT.measurable hm)
    · rw [hS.measure_preimage hm.nullMeasurableSet, hT.measure_preimage hm.nullMeasurableSet]
    · exact hle.mono fun _ h h' => lt_of_lt_of_le h' h
  filter_upwards [ae_all_iff.mpr ha, hle] with ω hω h
  refine h.eq_or_lt.elim id ?_
  intro hlt
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
  exact False.elim ((hω q hq').not_ge hq.le)

theorem stick_total : ∀ᵐ U ∂iid unitUniform, HasSum (stick U) 1 := by
  let S (U : ℕ → ℝ) := ∑' i, stick U i
  have hm : Measurable S := Measurable.tsum fun i =>
    (measurable_pi_apply i).comp measurable_stick
  have hfst : MeasurePreserving Prod.fst ((iid unitUniform).prod unitUniform)
      (iid unitUniform) := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd ((iid unitUniform).prod unitUniform)
      unitUniform := measurePreserving_snd
  have hu : ∀ᵐ p ∂(iid unitUniform).prod unitUniform, p.2 ∈ Set.Ioo (0:ℝ) 1 :=
    hsnd.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
  have h : ∀ᵐ p ∂(iid unitUniform).prod unitUniform, S p.1 ≤ S (prepend p) ∧
      (S p.1 = S (prepend p) → HasSum (stick p.1) 1) := by
    filter_upwards [hfst.quasiMeasurePreserving.ae unit_coordinates,
      (prepend_preserving _).quasiMeasurePreserving.ae unit_coordinates, hu] with p hp hp' hpu
    have he : S (prepend p) = 1-p.2+p.2*S p.1 := by
      unfold S
      rw [(stick_bounds hp').2.1.tsum_eq_zero_add, stick_prepend, ← tsum_mul_left]
      rfl
    have hb := (stick_bounds hp).2
    have hb' : S p.1 ≤ 1 := hb.2
    rw [he]
    constructor
    · nlinarith [hpu.2]
    · intro he'
      have hs : S p.1 = 1 := by nlinarith [hpu.2]
      exact hs ▸ hb.1.hasSum
  have he := ae_eq_of_stationary (prepend_preserving unitUniform) hfst hm
    (h.mono fun _ h => h.1)
  filter_upwards [Measure.ae_ae_of_ae_prod (h.and he)] with U hU
  obtain ⟨_,h1,h2⟩ := hU.exists
  exact h1.2 h2

theorem stick_pair_ne (i j : ℕ) (h : i < j) :
    ∀ᵐ U ∂iid unitUniform, stick U i ≠ stick U j := by
  have : NullSingletonClass unitUniform := by unfold unitUniform; infer_instance
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      have hm (i : ℕ) : Measurable fun U => stick U i :=
        (measurable_pi_apply i).comp measurable_stick
      rw [← (prepend_preserving unitUniform).map_eq, ae_map_iff measurable_prepend.aemeasurable
        (p := fun U => stick U 0 ≠ stick U (j+1)) (measurableSet_eq_fun (hm 0) (hm (j+1))).compl]
      rw [Measure.ae_prod_iff_ae_ae
        (p := fun p => stick (prepend p) 0 ≠ stick (prepend p) (j+1)) (measurable_prepend
        (measurableSet_eq_fun (hm 0) (hm (j+1))).compl)]
      filter_upwards [unit_coordinates] with U hU
      filter_upwards [unitUniform.ae_ne (1/(1+stick U j))] with u hu
      rw [stick_prepend]
      change 1-u ≠ u * stick U j
      intro he
      apply hu
      rw [eq_div_iff (by linarith [(stick_bounds hU).1 j] : 1+stick U j ≠ 0)]
      nlinarith
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hm (k : ℕ) : Measurable fun U => stick U k :=
        (measurable_pi_apply k).comp measurable_stick
      rw [← (prepend_preserving unitUniform).map_eq, ae_map_iff measurable_prepend.aemeasurable
        (p := fun U => stick U (i+1) ≠ stick U (j+1)) (measurableSet_eq_fun (hm (i+1)) (hm (j+1))).compl]
      have hfst : MeasurePreserving Prod.fst ((iid unitUniform).prod unitUniform)
          (iid unitUniform) := measurePreserving_fst
      have hsnd : MeasurePreserving Prod.snd ((iid unitUniform).prod unitUniform)
          unitUniform := measurePreserving_snd
      filter_upwards [hfst.quasiMeasurePreserving.ae (ih j (by omega)),
        hsnd.quasiMeasurePreserving.ae (unitUniform.ae_ne 0)] with p hp hpu
      rw [stick_prepend]
      exact fun he => hp (mul_left_cancel₀ hpu he)

theorem stick_injective : ∀ᵐ U ∂iid unitUniform, Function.Injective (stick U) := by
  have h : ∀ᵐ U ∂iid unitUniform, ∀ i j, i < j → stick U i ≠ stick U j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i < j
    · exact (stick_pair_ne i j h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [h] with U hU
  intro i j he
  rcases lt_trichotomy i j with hl|hl|hl
  · exact (hU i j hl he).elim
  · exact hl
  · exact (hU j i hl he.symm).elim

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℕ → ℝ}

theorem RankedPD.simplex (h : RankedPD μ V) (hr : ∀ᵐ ω ∂μ, Antitone (V ω)) :
    ∀ᵐ ω ∂μ, (∀ i, 0 ≤ V ω i) ∧ HasSum (V ω) 1 ∧ StrictAnti (V ω) := by
  obtain ⟨U,hU,he⟩ := h
  filter_upwards [hr, he, hU.quasiMeasurePreserving.ae unit_coordinates,
    hU.quasiMeasurePreserving.ae stick_total, hU.quasiMeasurePreserving.ae stick_injective]
    with ω ha he' hu hs hi
  obtain ⟨e,hv⟩ := he'
  rw [hv] at ha ⊢
  refine ⟨fun i => ((stick_bounds hu).1 (e i)).le, e.hasSum_iff.mpr hs, ?_⟩
  intro i j hij
  exact lt_of_le_of_ne (ha hij.le) (fun heq => hij.ne (e.injective (hi heq.symm)))

end BeyondBox.DivisorProfile
