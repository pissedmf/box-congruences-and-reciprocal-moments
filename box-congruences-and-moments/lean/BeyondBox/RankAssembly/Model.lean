module

public import BeyondBox.RankAssembly.Area

/-!
# Constructing the binding model on exact square-part strata
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Real BeyondBox.GranvilleCount BeyondBox.TwistParameters
open scoped Classical

namespace BeyondBox.RankAssembly


variable {A U V J I : Type} [MeasurableSpace A] [MeasurableSpace U]
    [Fintype I] [Fintype J] [Nonempty J]
    {F : Form V} {D : Degrees J I} {accepted : ℝ → Finset V}
    {u : V → J → I → ℝ} {c β : ℝ} {W : Binding (A × U) F D accepted u c β}
    {f : ℤ[X]} {n : ℕ} {σ : Measure A} {ν : Measure U}
    [IsFiniteMeasure σ] [IsFiniteMeasure ν] {Z : ℕ → A → ℝ}

local instance restricted_finite (P : RankStrata.Profile U f n ν) (t : ℕ) :
    IsFiniteMeasure (P.restrict t) := by unfold RankStrata.Profile.restrict; infer_instance

/-- Only the geometric cut, a positive real sector, the finite grids and the
primitive cylinder law are required. Both integral bounds follow from them. -/
def model (S : Binding.Samples W) (P : RankStrata.Profile U f n ν)
    (hd : f.natDegree ≤ n) (hq : n ≤ f.natDegree + 1) (h : ComplexSimple f)
    (Q : Sector σ Z) (hm : ∀ t, Measurable (Z t)) (hz : ∀ t x, 0 ≤ Z t x)
    (hs : ∀ L : ℝ, 1 ≤ L → ∀ b, Measurable (S.bracket L b)) : Binding.Model S := by
  let ξ := fun t => σ.prod (P.restrict t)
  let M := P.massData hd hq h
  let α := σ.real Set.univ
  let B := S.disk^2/2 * α
  let E := 2 * exp W.B * S.E * S.disk * α
  let C := max M.cap (max B E)
  have hC : M.cap ≤ C := le_max_left _ _
  have hb : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have he : E ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc := M.cap_pos.trans_le hC
  have hf (t : ℕ) : IsFiniteMeasure (ξ t) := by unfold ξ; infer_instance
  have hh (t : ℕ) : (ξ t).real Set.univ = α * M.mass t := by
    change (σ.prod (P.restrict t)).real Set.univ =
      σ.real Set.univ * (P.restrict t).real Set.univ
    simpa only [Set.univ_prod_univ] using
      (measureReal_prod_prod (μ := σ) (ν := P.restrict t) Set.univ Set.univ)
  have hr := measurable_radius S (fun L hL => hs L hL true)
  have hi (t : ℕ) := slice_integrable (ξ t) hr (hm t) (radius_bound S) (hz t)
  let d : Strata := {
    mass := M.mass
    integral := fun t => ∫ x, Polar.slice (W.radius x) (Z t x.1) ∂ξ t
    cap := C
    sector := σ.real Q.set * (min (exp (-W.B)) Q.r ^ 2 / 2)
    cap_pos := hc
    sector_pos := mul_pos Q.measure (div_pos
      (pow_pos (lt_min (exp_pos _) Q.positive) _) (by norm_num))
    zero := M.zero
    nonneg := M.nonneg
    support := M.support
    density := fun t ht => (M.density t ht).trans (mul_le_mul_of_nonneg_right hC (by positivity))
    lower := by
      intro t
      rcases Nat.eq_zero_or_pos t with ht|ht
      · rw [ht,M.zero,mul_zero]
        exact integral_nonneg fun _ => div_nonneg (sq_nonneg _) (by norm_num)
      exact sector_area (P.restrict t) Q ht (exp_pos _).le (fun x => (W.bounds x).1) (hi t)
    upper := fun t => area_ceiling (radius_bound S) (fun x => hz t x.1)
      (hh t) (M.nonneg t) (fun ht => ht ▸ M.zero) hb hc }
  exact {
    strata := d
    α := α
    μ := ξ
    Z := fun t x => Z t x.1
    finite := hf
    mass := hh
    cap := hb
    error := he
    nonneg := fun t x => hz t x.1
    integrable := hi
    cells := fun L hL b t => slice_integrable (ξ t) (hs L hL b) (hm t)
      (S.bounds hL b) (hz t)
    area := fun _ => rfl }

end BeyondBox.RankAssembly
