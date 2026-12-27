module

public import BeyondBox.RandomOscillation.Endpoints
public import BeyondBox.RandomOscillation.Phase
public import BeyondBox.RandomOscillation.MatrixBridge
public import BeyondBox.RandomOscillation.Profiles
public import BeyondBox.RandomOscillation.Rows

/-!
# The conditional Fourier estimate for one construction
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Module
open BeyondBox.ProductDensity BeyondBox.DigitMatrix
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped ProbabilityTheory

variable {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
  {m : ℕ} {p h b ρ C Δ χ K R : ℝ} {v : D ↪ ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {ν : Measure (ℕ → D)} [IsProbabilityMeasure ν]

/-- The geometric input is restricted to a purely deterministic volume
estimate. The profile contains no random data. -/
def ProfileInput (S : Finset (Fin m → ℝ)) (B K : ℝ) : Prop :=
  ∀ (J : ℕ) (R : ℝ), 0 < R → R ≤ exp (B * (J + 1 : ℝ)) →
    ∃ ps : Finset (Fin J → Submodule ℝ (Fin m → ℝ)),
      (ps.card : ℝ) ≤ K * (1 + J : ℝ)^m ∧ (∀ ξ, profile S B ξ ∈ ps) ∧
      ∀ q ∈ ps, volume.real {ξ : Fin m → ℝ | (∀ i, |ξ i| ≤ 2 * R) ∧ profile S B ξ = q} ≤
        K * exp (B * ((∑ j, (m - finrank ℝ (q j)) : ℕ) : ℝ))

namespace Rates

variable (r : Rates m p h b ρ (Fintype.card D) Δ χ)
  {y : ℕ → ℝ} {θ : Measure (ℕ → ℝ)} [IsProbabilityMeasure θ]

/-- Pointwise bound after the two changes of integration order. -/
theorem G_envelope (hC : 1 ≤ C) (hν : Prefix ν C h) (dif : Bool)
    (hθ : θ = (r.interiors μ y).map (rebuild y)) (hs : ∀ᵐ P ∂θ, Summable P)
    (hR : 1 ≤ R) (hg : r.Good μ y (r.blocks R))
    (hrank : RankInput v C h m (r.blocks R * (r.l+1)))
    (hanti : AntiInput v C h b ρ Δ m (r.blocks R * (r.l+1)))
    (ξ : Fin m → ℝ) (hξ : ∀ i, ξ i ∈ freq R) :
    G θ (fun P => hat (law v ν dif P)) ξ ≤
      r.envelope C (r.blocks R)
        (totalCodim r.l (profile (J := r.blocks R) (dictionary m v) r.B ξ)) := by
  let f := fun P d t => wave (-(project v dif P d * t))
  have hf (t : ℝ) : Measurable fun p : (ℕ → ℝ) × (ℕ → D) => f p.1 p.2 t :=
    continuous_wave.measurable.comp
      (((measurable_project_uncurry v dif).mul measurable_const).neg)
  have hhat : (fun P => hat (law v ν dif P)) = fun P t => ∫ d, f P d t ∂ν :=
    funext fun _ => funext fun _ => hat_law _ _ _ _ _
  rw [hhat]
  refine (G_le_integral_rows (f := f) hf (fun _ _ _ => (norm_wave _).le) ξ).trans ?_
  obtain ⟨bad,hbad,hgood⟩ := hg
  let κ := fun j : ℕ => (blockLaw μ r.l).condKernel (y j)
  let a := fun (w : Fin m → ℕ → D) (j : Fin (r.blocks R)) =>
    ‖osc (κ j.val) (coeff y (scalar v dif w ξ) j.val)‖
  have hcol := r.digit_estimates hR hC hν dif ξ hξ hrank hanti
  refine r.envelope_of_blocks (a := a) hC hcol hbad (fun _ => norm_nonneg _)
    (ae_of_all _ fun w => ?_) (fun _ _ => norm_nonneg _) (fun _ _ => norm_osc_le_one _) ?_
  · rw [hθ] at hs ⊢
    exact phase_bound v dif w ξ y κ hs _
  · intro w j hj
    obtain ⟨_,hj',i,hi⟩ := mem_filter.mp hj
    exact hgood j hj' (fun i => scalar v dif w ξ (slot j.val i.succ)) i hi

/-- The outer measure of every listed profile is finite because its
frequency coordinates lie in a bounded box. -/
lemma profile_finite (S : Finset (Fin m → ℝ)) (B R : ℝ) {J : ℕ}
    (q : Fin J → Submodule ℝ (Fin m → ℝ)) :
    volume {ξ : Fin m → ℝ | (∀ i, |ξ i| ≤ 2 * R) ∧ profile S B ξ = q} ≠ ⊤ := by
  have hsub : {ξ : Fin m → ℝ | (∀ i, |ξ i| ≤ 2 * R) ∧ profile S B ξ = q} ⊆
      Set.Icc (fun _ => -(2*R)) (fun _ => 2*R) :=
    fun _ h => ⟨fun i => (abs_le.mp (h.1 i)).1, fun i => (abs_le.mp (h.1 i)).2⟩
  exact (measure_mono hsub |>.trans_lt isCompact_Icc.measure_lt_top).ne

theorem covered_G (hC : 1 ≤ C) (hν : Prefix ν C h) (dif : Bool)
    (hθ : θ = (r.interiors μ y).map (rebuild y)) (hs : ∀ᵐ P ∂θ, Summable P)
    (hR : 1 ≤ R) (hg : r.Good μ y (r.blocks R))
    (hrank : RankInput v C h m (r.blocks R * (r.l+1)))
    (hanti : AntiInput v C h b ρ Δ m (r.blocks R * (r.l+1)))
    (hvol : ProfileInput (dictionary m v) r.B K) :
    r.Covered C K R (G θ fun P => hat (law v ν dif P)) := by
  let J := r.blocks R
  let S := dictionary m v
  have hr := zero_lt_one.trans_le hR
  obtain ⟨ps,hcard,hmem,hv⟩ := hvol J R hr (r.radius_upper hr)
  let A := fun q : Fin J → Submodule ℝ (Fin m → ℝ) =>
    {ξ : Fin m → ℝ | (∀ i, |ξ i| ≤ 2 * R) ∧ profile S r.B ξ = q}
  refine ⟨_,ps,A,fun q => totalCodim r.l q,hcard,?_,?_⟩
  · intro q hq
    refine ⟨Nat.cast_nonneg _, profile_finite _ _ _ _, ?_⟩
    change volume.real (A q) ≤ K * exp (r.a * (totalCodim r.l q : ℝ))
    rw [totalCodim_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    exact hv q hq
  · intro ξ hξ
    exact ⟨_,hmem ξ,⟨fun i => (hξ i).2,rfl⟩,
      r.G_envelope hC hν dif hθ hs hR hg hrank hanti ξ hξ⟩

/-- Conditional estimate at each order for which the separate finite
matrix and profile estimates are available. -/
theorem conditional_Lp (hC : 1 ≤ C) (hν : Prefix ν C h) (dif : Bool)
    (ha : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u)
    (hi : Integrable log μ) (hχ : 0 < χ) (he : (∫ u, log u ∂μ) = -χ)
    (hrank : ∀ n, RankInput v C h m n)
    (hanti : ∀ᶠ n in atTop, AntiInput v C h b ρ Δ m n)
    (hK : 0 ≤ K) (hvol : ProfileInput (dictionary m v) r.B K) :
    ∀ᵐ y ∂endpointLaw μ r.l, ∀ᶠ R : ℝ in atTop,
        (∫ ξ, G (endpointKernel μ r.l y) (fun P => hat (law v ν dif P)) ξ ^ p ∂bandMeasure m R) ≤
          R ^ (-12*p) := by
  obtain ⟨θ,hθ,ht,hy⟩ := r.environment ha hp hi hχ he
  have hj := joint_path_law hp ht (hy.mono fun _ h => h.1)
  obtain ⟨hl,hk⟩ := endpoint_identification hj
  rw [hl] at hk ⊢
  filter_upwards [hy, hk] with y h hky
  rw [hky]
  obtain ⟨hmap,hs,hg⟩ := h
  have hn : Tendsto (fun R => r.blocks R * (r.l+1)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) r.blocks_tendsto
  apply r.eventually_Lp (C := C) hK (G_nonneg _ _)
  filter_upwards [eventually_ge_atTop 1, r.blocks_tendsto.eventually hg, hn.eventually hanti]
    with R hR hgood hA
  exact r.covered_G hC hν dif hmap hs hR hgood (hrank _) hA hvol

end Rates

variable [Nonempty D]

theorem eventually_endpoint_Lp_of_inputs (v : D ↪ ℝ) (dif : Bool)
    (hC : 1 ≤ C) (hν : Prefix ν C h) (ha : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u)
    (hi : Integrable log μ) (hχ : 0 < χ) (he : (∫ u, log u ∂μ) = -χ)
    (hp' : 1 ≤ p) (hgap : χ < h*p)
    (hΔ : 0 < Δ)
    (hrank : ∀ m n, RankInput v C h m n)
    (hanti : ∃ b ρ : ℝ, 0 < b ∧ 0 < ρ ∧
        ∀ᶠ m in atTop, ∀ᶠ n in atTop, AntiInput v C h b ρ Δ m n)
    (hvol : ∀ (m : ℕ) (B : ℝ), 0 ≤ B → ∃ K : ℝ, 0 < K ∧ ProfileInput (dictionary m v) B K) :
    ∀ᶠ m : ℕ in atTop, ∃ l : ℕ, ∀ᵐ y ∂endpointLaw μ l, ∀ᶠ R : ℝ in atTop,
      (∫ ξ, G (endpointKernel μ l y) (fun P => hat (law v ν dif P)) ξ ^ p ∂bandMeasure m R) ≤
        R ^ (-12*p) := by
  obtain ⟨b,ρ,hb,hρ,hanti⟩ := hanti
  have hM : (1 : ℝ) ≤ Fintype.card D := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := D))
  filter_upwards [eventually_rates hp' hχ hgap hb hρ hM hΔ, hanti] with m hr hA
  obtain ⟨r⟩ := hr
  obtain ⟨K,hK,hv⟩ := hvol m r.B r.B_pos.le
  exact ⟨r.l, r.conditional_Lp hC hν dif ha hp hi hχ he (hrank m) hA hK.le hv⟩

end BeyondBox.RandomOscillation
