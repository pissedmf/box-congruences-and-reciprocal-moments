module

public import BeyondBox.SphereRestriction.Restriction
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Compact toral arcs from smooth local lifts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open Filter
open scoped Topology

variable {d : ℕ} {T : ℝ}

/-- A twice continuously differentiable germ extends to a globally defined
function of the same regularity, without changing its values near the centre. -/
private lemma extend_germ {f : ℝ → ℝ} {s : ℝ} (h : ContDiffAt ℝ 2 f s) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ f =ᶠ[𝓝 s] g := by
  obtain ⟨r, hr, hf⟩ := Metric.mem_nhds_iff.mp (h.eventually (by decide))
  let b : ContDiffBump s := ⟨r/4, r/2, by linarith, by linarith⟩
  refine ⟨fun x => b x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Metric.ball s r
    · exact b.contDiffAt.mul (hf ht)
    have hd : b.rOut < dist t s := by
      rw [Metric.mem_ball, not_lt] at ht
      change r/2 < _
      linarith
    have hc : ContinuousAt (fun u => dist u s) t := by fun_prop
    have hz : ContDiffAt ℝ 2 (fun _ : ℝ => (0:ℝ)) t := contDiffAt_const
    apply hz.congr_of_eventuallyEq
    filter_upwards [hc.eventually (Ioi_mem_nhds hd)] with u hu
    rw [b.zero_of_le_dist (show b.rOut < dist u s from hu).le, zero_mul]
  · filter_upwards [b.eventuallyEq_one] with u hu
    rw [show b u = 1 from hu, one_mul]

/-- Arclength parametrization expressed in a local torus coordinate lift. -/
def Fits (γ : ℝ → UnitAddTorus (Fin d)) (y : ℝ → Fin d → ℝ) (s : ℝ) : Prop :=
  γ s = wrap (y s) ∧ ∑ j, (deriv (fun t => y t j) s)^2 = 1

/-- A compact arclength arc of class C², with only local lifts required. The
position and speed conditions hold relative to the measured interval. -/
def ArclengthArc (γ : ℝ → UnitAddTorus (Fin d)) (T : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) T, ∃ y : ℝ → Fin d → ℝ,
    (∀ j, ContDiffAt ℝ 2 (fun t => y t j) s) ∧
      ∀ᶠ t in 𝓝 s, t ∈ Set.Icc (0:ℝ) T → Fits γ y t

variable {γ : ℝ → UnitAddTorus (Fin d)}

private lemma ArclengthArc.extend (h : ArclengthArc γ T) (s : Set.Icc (0:ℝ) T) :
    ∃ y : ℝ → Fin d → ℝ, (∀ j, ContDiff ℝ 2 (fun t => y t j)) ∧
      ∀ᶠ t in 𝓝 s.val, t ∈ Set.Icc (0:ℝ) T → Fits γ y t := by
  obtain ⟨y, hy, hf⟩ := h s s.property
  choose g hg he using fun j => extend_germ (hy j)
  refine ⟨fun t j => g j t, hg, ?_⟩
  have h0 : ∀ᶠ t in 𝓝 s.val, ∀ j, y t j = g j t := eventually_all.mpr he
  have h1 : ∀ᶠ t in 𝓝 s.val, ∀ j, deriv (fun r => y r j) t = deriv (g j) t :=
    eventually_all.mpr fun j => (he j).deriv
  filter_upwards [hf, h0, h1] with t ht hval hd
  intro hmem
  refine ⟨(ht hmem).1.trans (congrArg wrap (funext hval)), ?_⟩
  simpa only [hd] using (ht hmem).2

/-- The interval can be partitioned into finitely many arcs, each tested
using its own real lift. The partition is independent of the spectral radius. -/
theorem ArclengthArc.partition (h : ArclengthArc γ T) (hT : 0 ≤ T) :
    ∃ (a : ℕ → ℝ) (N : ℕ), a 0 = 0 ∧ a N = T ∧ Monotone a ∧
      ∀ i, ∃ y : ℝ → Fin d → ℝ, (∀ j, ContDiff ℝ 2 (fun t => y t j)) ∧
        ∀ s ∈ Set.Icc (a i) (a (i+1)), Fits γ y s := by
  choose y hy hf using h.extend
  let U (s : Set.Icc (0:ℝ) T) := (Subtype.val : Set.Icc (0:ℝ) T → ℝ) ⁻¹'
    interior {t | t ∈ Set.Icc (0:ℝ) T → Fits γ (y s) t}
  have ho (s) : IsOpen (U s) := isOpen_interior.preimage continuous_subtypeVal
  have hc : Set.univ ⊆ ⋃ s, U s := by
    intro s _
    exact Set.mem_iUnion.mpr ⟨s, mem_interior_iff_mem_nhds.mpr (hf s)⟩
  obtain ⟨a, ha, hm, ⟨N,hN⟩, hp⟩ := exists_monotone_Icc_subset_open_cover_Icc hT ho hc
  refine ⟨fun i => (a i).val, N, ha, hN N le_rfl, fun _ _ hij => hm hij, ?_⟩
  intro i
  obtain ⟨s,hs⟩ := hp i
  refine ⟨y s, hy s, ?_⟩
  intro t ht
  have ht' : t ∈ Set.Icc (0:ℝ) T := ⟨(a i).property.1.trans ht.1,
    ht.2.trans (a (i+1)).property.2⟩
  have hu := hs (show (⟨t,ht'⟩ : Set.Icc (0:ℝ) T) ∈ Set.Icc (a i) (a (i+1)) from ht)
  exact interior_subset hu ht'

end BeyondBox.SphereRestriction
