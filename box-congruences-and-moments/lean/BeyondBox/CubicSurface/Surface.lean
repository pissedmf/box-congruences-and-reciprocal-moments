module

public import BeyondBox.CubicSurface.Project
public import BeyondBox.CubicSurface.Orbit
public import BeyondBox.CubicSurface.Tangent
public import BeyondBox.CubicRows.Main
public import BeyondBox.CubicWeights.Tent

/-!
# Uniform surface data for the finite stationary-phase argument
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open Filter CubicFourier

theorem surface_models (h : Standard) :
    ∃ d : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, 64980000 < p → p % 15 = 2 →
      @SurfaceModels p ⟨hp⟩ d := by
  obtain ⟨B,hB⟩ := h.projection 4 (formula ℤ).size
  refine ⟨allowance B,?_⟩
  intro p hp hbig hm
  let _ : Fact p.Prime := ⟨hp⟩
  let Ω := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) Ω
  have ne (n : ℕ) (hn : 0 < n) (hn' : n ≤ 64980000) : (n : Ω) ≠ 0 := by
    have e : (n : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hn (hn'.trans_lt hbig)
    rw [← map_natCast ι n]
    exact (map_ne_zero_iff ι ι.injective).mpr e
  have h2 : (2 : Ω) ≠ 0 := by simpa using ne 2 (by decide) (by decide)
  have h3 : (3 : Ω) ≠ 0 := by simpa using ne 3 (by decide) (by decide)
  have h5 : (5 : Ω) ≠ 0 := by simpa using ne 5 (by decide) (by decide)
  have hchar : (64980000 : Ω) ≠ 0 := by simpa using ne 64980000 (by decide) le_rfl
  obtain ⟨s⟩ := has_slopes h2 h3 h5
  intro b c hc sep
  have hi : Function.Injective (shifts b) := CubicRows.separated_inj sep
  have hs := smooth ι (shifts b) h2 h3
  have ht := transitive ι (shifts b) s (by omega) hm hi h2 h3
  have hr := full_rank ι (shifts b) h2 hchar
  have hi' := h.orbit _ ι hs ⟨hr.choose,hr.choose_spec.1⟩ ht
  have hd := h.jacobian _ ι hs hr
  exact projections h2 hc h.bezout hi' hd
    (hB _ ι (fun _ => formula_size _) (fun i => (hs i).1))

theorem geometry (r : CubicRows.Standard) (h : Standard) : CubicWeights.Geometry true := by
  obtain ⟨d,hd⟩ := surface_models h
  refine ⟨1377,d,?_⟩
  filter_upwards [eventually_gt_atTop 64980000] with p hbig
  intro hp hm
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨CubicRows.rows r (by omega) hm,fun _ => hd p hp hbig hm⟩

theorem period_geometry (r : CubicRows.Standard) : CubicWeights.Geometry false := by
  refine ⟨1377,0,?_⟩
  filter_upwards [eventually_gt_atTop 81] with p hbig
  intro hp hm
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨CubicRows.rows r hbig hm,fun he => by cases he⟩

end BeyondBox.CubicSurface
