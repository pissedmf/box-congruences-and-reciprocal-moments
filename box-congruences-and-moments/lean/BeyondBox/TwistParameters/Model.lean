module

public import BeyondBox.TwistParameters.Sectors

/-!
# The binding coefficient as an integral over exact local strata
-/

@[expose] public section

noncomputable section

open Finset Real Filter MeasureTheory Asymptotics
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Binding

variable {V J I Ω : Type*} [Fintype I] [Fintype J] [Nonempty J] [MeasurableSpace Ω]
  {F : Form V} {D : Degrees J I} {accepted : ℝ → Finset V}
  {pointHeight : V → J → I → ℝ} {c β : ℝ}
  {U : Binding Ω F D accepted pointHeight c β}

/-- On Ω the measure at t is angular length times Haar measure restricted to
the exact stratum. Z is zero on excluded signs. At the transition it also
imposes the homogeneous form cutoff, clipped at a radius above the disk. -/
structure Model (S : Samples U) where
  strata : Strata
  α : ℝ
  μ : ℕ → Measure Ω
  Z : ℕ → Ω → ℝ
  finite : ∀ t, IsFiniteMeasure (μ t)
  mass : ∀ t, (μ t).real Set.univ = α * strata.mass t
  cap : S.disk^2/2 * α ≤ strata.cap
  error : (2 * exp U.B * S.E) * S.disk * α ≤ strata.cap
  nonneg : ∀ t x, 0 ≤ Z t x
  integrable : ∀ t, Integrable (fun x => Polar.slice (U.radius x) (Z t x)) (μ t)
  cells : ∀ L : ℝ, 1 ≤ L → ∀ b t,
    Integrable (fun x => Polar.slice (S.bracket L b x) (Z t x)) (μ t)
  area : ∀ t, strata.integral t = ∫ x, Polar.slice (U.radius x) (Z t x) ∂μ t

namespace Model

variable {S : Samples U} (M : Model S)

def volume (L : ℝ) (b : Bool) (s t : ℕ) :=
  ∫ x, Polar.slice (S.bracket L b x) (M.Z s x) ∂M.μ t

def coefficient := ∑' t, ∫ x, Polar.slice (U.radius x) (M.Z t x) ∂M.μ t

lemma coefficient_eq : M.coefficient = M.strata.constant :=
  tsum_congr fun t => (M.area t).symm

lemma approximation {L : ℝ} (hL : 1 ≤ L) (b : Bool) :
    Approx M.strata (M.volume L b) L S.θ := by
  have he := S.error
  have hR (x : Ω) : 0 ≤ U.radius x ∧ U.radius x ≤ S.disk :=
    ⟨(exp_pos _).le.trans (U.bounds x).1,
     (U.bounds x).2.trans (le_add_of_nonneg_right (by positivity))⟩
  exact Polar.approx M.finite M.mass M.cap M.error hR (S.bounds hL b)
    M.nonneg hL (S.change_radius hL b) M.integrable (M.cells L hL b) M.area

/-- The finite bad-prime modulus is bounded by K times L^r. At most H times L
angular sectors are needed, each with at most q² residue pairs. -/
structure Grids (M : Model S) where
  r : ℕ
  K : ℝ
  H : ℝ
  C : ℝ
  modulus : 0 ≤ K
  sectors : 0 ≤ H
  cost : 0 < C
  combined : H * K^2 ≤ C
  cells : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ X : ℝ in atTop, ∀ b, ∀ e ∈ cuts (X ^ δ),
    ∃ (G : Plane.Grid (F.box (X ^ (β/2+δ/4))) F.part (S.pass X (X ^ δ) b)
      (M.volume (X ^ δ) b) e (X ^ β) (X ^ (β/2+δ/4)) C) (m : ℕ),
      G.q = m * (e.1 * e.2)^2 ∧ (m : ℝ) ≤ K * (X ^ δ) ^ (r : ℝ) ∧
      (G.cells.card : ℝ) ≤ H * X ^ δ * (G.q : ℝ)^2

def parameters (G : Grids M) : ParameterData accepted F.height β :=
  F.parameters (D := M.strata) (bad := U.bad) (θ := S.θ) (κ := 9 + 2*(G.r : ℝ))
    U.exponent G.cost (by positivity) S.exponent zero_lt_one U.high (by
      intro δ hd hδ
      filter_upwards [G.cells δ hd hδ, S.sandwich hd, eventually_ge_atTop (1 : ℝ)]
        with X hgeo htest hX
      have hL := Real.one_le_rpow hX hd.le
      exact ⟨{
        pass := S.pass X (X ^ δ)
        volume := M.volume (X ^ δ)
        inner := fun v _ hv => (htest v hv).1
        outer := fun v _ hv => (htest v hv).2
        approx := M.approximation hL
        tiled := by
          intro b e he
          obtain ⟨R, m, hq, hm, hn⟩ := hgeo b e he
          refine ⟨R, ?_⟩
          have hN : (R.cells.card : ℝ) ≤ G.H * (X ^ δ) ^ (1:ℝ) * (R.q : ℝ)^2 := by
            simpa using hn
          have h := Plane.cell_bound hL he hq hm hN G.modulus G.sectors
          rw [show (1 : ℝ) + 2*G.r + 8 = 9 + 2*(G.r : ℝ) by ring] at h
          have hl := zero_le_one.trans hL
          exact h.trans (mul_le_mul_of_nonneg_right G.combined (by positivity))
      }⟩)

/-- A positive leading coefficient including the endpoint β n = 2 and
allowing several tuples to pass simultaneously. -/
theorem asymptotic (G : Grids M) : 0 < M.coefficient ∧ ∃ η : ℝ, 0 < η ∧
    (fun X : ℝ => ((accepted X).card : ℝ) - M.coefficient * X ^ β)
      =O[atTop] (fun X => X ^ (β - η)) := by
  rw [M.coefficient_eq]
  exact ⟨M.strata.constant_pos, (M.parameters G).asymptotic⟩

end Model

end Binding

end BeyondBox.TwistParameters
