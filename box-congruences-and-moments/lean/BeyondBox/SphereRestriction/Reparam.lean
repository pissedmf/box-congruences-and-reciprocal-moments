module

public import BeyondBox.SphereRestriction.ArcRestriction
public import BeyondBox.SphereRestriction.Speed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Regular parametrizations and arclength measure
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open Filter SphereBands
open scoped Topology

variable {d : ℕ} {γ : ℝ → UnitAddTorus (Fin d)} {T : ℝ} {σ : ℝ → ℝ}

/-- A regular compact parametrized toral curve with speed σ. Both the
position and the derivative are tested in independent local lifts. -/
def RegularArc (γ : ℝ → UnitAddTorus (Fin d)) (σ : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) T, ContDiffAt ℝ 1 σ s ∧ 0 < σ s ∧
    ∃ y : ℝ → Fin d → ℝ, (∀ j, ContDiffAt ℝ 2 (fun t => y t j) s) ∧
      ∀ᶠ t in 𝓝 s, t ∈ Set.Icc (0:ℝ) T →
        γ t = wrap (y t) ∧ ∑ j, (deriv (fun r => y r j) t)^2 = σ t ^ 2

/-- Arclength reparametrization, including the exact integral substitution
for an arbitrary real integrand on the torus. -/
theorem RegularArc.arclength (h : RegularArc γ σ T) (hT : 0 ≤ T) :
    ∃ (L : ℝ) (Γ : ℝ → UnitAddTorus (Fin d)), 0 ≤ L ∧ ArclengthArc Γ L ∧
      ∀ f : UnitAddTorus (Fin d) → ℝ,
        (∫ t in (0:ℝ)..T, f (γ t) * σ t) = ∫ u in (0:ℝ)..L, f (Γ u) := by
  obtain ⟨τ,ρ,h0,hm,hc,hi,hd⟩ := arclength_change (σ := σ) hT
    (fun t ht => ⟨(h t ht).1, (h t ht).2.1⟩)
  have him : Set.Icc (0:ℝ) (τ T) ⊆ τ '' Set.Icc (0:ℝ) T := by
    simpa only [h0] using intermediate_value_Icc hT hc.continuousOn
  refine ⟨τ T, γ ∘ ρ, h0.ge.trans (hm.monotone hT), ?_, ?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := him hu
    obtain ⟨_,_,y,hy,hf⟩ := h t ht
    have hinv := (hd t ht).2.2
    refine ⟨y ∘ ρ, ?_, ?_⟩
    · intro j
      have hy' : ContDiffAt ℝ 2 (fun s => y s j) (ρ (τ t)) := by rw [hi]; exact hy j
      exact hy'.comp _ hinv
    have hy' : ∀ᶠ s in 𝓝 t, ∀ j, DifferentiableAt ℝ (fun v => y v j) s :=
      eventually_all.mpr fun j => ((hy j).eventually (by decide)).mono
        fun _ h' => h'.differentiableAt (by decide)
    have htend : Tendsto ρ (𝓝 (τ t)) (𝓝 t) := by
      simpa only [hi] using hinv.continuousAt.tendsto
    filter_upwards [htend.eventually hf, htend.eventually hy'] with v hv hdy
    intro hmem
    obtain ⟨s,hs,rfl⟩ := him hmem
    rw [hi] at hv hdy
    obtain ⟨he,hspeed⟩ := hv hs
    constructor
    · simpa only [Function.comp_apply, hi] using he
    · have hder (j) : deriv (fun r => (y ∘ ρ) r j) (τ s) =
          deriv (fun v => y v j) s * (σ s)⁻¹ := by
        have hys : HasDerivAt (fun v => y v j) (deriv (fun v => y v j) s) (ρ (τ s)) := by
          rw [hi]
          exact (hdy j).hasDerivAt
        exact (hys.comp _ (hd s hs).2.1).deriv
      simp_rw [hder, mul_pow]
      rw [← sum_mul, hspeed, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (h s hs).2.1.ne')]
  · intro f
    have ht (s : ℝ) (hs : s ∈ Set.Ioo (min 0 T) (max 0 T)) : s ∈ Set.Icc (0:ℝ) T := by
      rw [min_eq_left hT, max_eq_right hT] at hs
      exact ⟨hs.1.le, hs.2.le⟩
    have hchange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := T) (f := τ) (f' := σ) (g := fun s => f (γ (ρ s))) hc.continuousOn
      (fun s hs => (hd s (ht _ hs)).1) (fun s hs => (h s (ht _ hs)).2.1.le)
    simpa only [Function.comp_apply, hi, h0] using hchange

/-- The restriction bound for a compact regular curve, measured with
arclength even when the supplied parameter has nonconstant speed. -/
theorem torus_regular (hb : OneBand 3) {ε : ℝ} {γ : ℝ → UnitAddTorus (Fin 3)}
    (he : 0 < ε) (hT : 0 ≤ T) (hg : RegularArc γ σ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      Real.sqrt (∫ s in (0:ℝ)..T, ‖toral A c (γ s)‖ ^ 2 * σ s) ≤
        C * R ^ ((1:ℝ)/4 + ε) * haarNorm (toral A c) := by
  obtain ⟨L,Γ,hL,hΓ,hchange⟩ := hg.arclength hT
  obtain ⟨C,hc,hC⟩ := torus_arc hb he hL hΓ
  refine ⟨C,hc,?_⟩
  intro R A c hR hA
  rw [hchange (fun y => ‖toral A c y‖^2)]
  exact hC R A c hR hA

end BeyondBox.SphereRestriction
