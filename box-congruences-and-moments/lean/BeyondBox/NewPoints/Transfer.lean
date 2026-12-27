module

public import BeyondBox.NewPoints.Trace
public import BeyondBox.NewPoints.Actions
public import BeyondBox.NewDiscriminant.Single
public import BeyondBox.MovingSupports.Endpoint

/-!
# From rational fixed-pair geometry to the product inequalities
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments.Geometry BeyondBox.MovingSupports BeyondBox.NewDiscriminant
open scoped Classical

namespace BeyondBox.NewPoints

variable {P Y G : Type} [Group G] {S : SupportSystem P Y} {h : P → ℝ}
  {disc : P → ℕ} {ok : Finset P → Prop} {X : ℕ → ℝ} {A : ℕ → Finset P}
  {y : ℕ → Y} {r N n d : ℕ} {α γ C₁ b₀ : ℝ}
  {pairs : FixedPair → Prop} {ind : G → ℕ}

/-- Fixed-family input at good primes. The curve case uses bounded-degree
cuts and a linear bound for the number of reductions. The higher-dimensional
case uses two algebraically independent coordinates. -/
def SmoothCharts (X : ℕ → ℝ) (A : ℕ → Finset P) (F : Family P N) : Prop :=
  ∀ lam μ : ℝ, 0 < lam → lam < μ →
    ∃ C : MovingChart X lam μ A F.fibre F.degree F.transverse, C.Curve ∨ C.Higher

theorem Sample.auxiliary (e : Sample S disc h ok X A y r α γ)
    {F : Family P N} (hc : ChartCuts S y F) (hr : SmoothCharts X A F)
    (hb : Barthe) {lam μ : ℝ} (hl : 0 < lam) (hlμ : lam < μ)
    (hμ : μ < γ) : F.Spanning X A lam μ := by
  obtain ⟨c,hc',hA⟩ := e.many
  obtain ⟨C,hC⟩ := hr lam μ hl hlμ
  have hg : Growth X lam μ A := ⟨e.tends,hl,hlμ,γ,c,hμ,hc',hA⟩
  exact MovingChart.select hC hg hb (e.tests hc)

/-- One curve, its fixed single-site geometry and the available families.
The family construction only receives escape, the original support degree
bound and the logarithmic height cutoff. It has no target exponent input. -/
structure CurveData (pairs : FixedPair → Prop) (ind : G → ℕ) (n : ℕ)
    (S : SupportSystem P Y) (disc : P → ℕ) (h : P → ℝ) where
  positive : 0 < n
  disc_pos : ∀ x, 0 < disc x
  nonneg : ∀ x, 0 ≤ h x
  decomposition : S.Decomposition
  strata : Strata P
  fixedModels : ∀ z, 0 < strata.dimension z → strata.integral z →
    Nonempty (Single pairs ind n (strata.dimension z) disc h (strata.generic z))
  family : ∀ {X A y r}, Prepared S X A y h r →
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ (bad : ℕ → Set P) (K d N : ℕ) (C₁ : ℝ),
        (∀ᶠ i in atTop, S.Cover (y (u i)) K (bad i)) ∧
        ∃ p : Presentation pairs ind S (X ∘ u) (restrictTo A u bad) (y ∘ u)
            h disc r n d N C₁, SmoothCharts (X ∘ u) (restrictTo A u bad) p.F

/-- Analytic and conjectural inputs, separate from geometry. -/
structure Inputs (pairs : FixedPair → Prop) : Prop where
  vojta : Truncated (FixedPair.dataOf pairs)
  radial : Barthe

variable [Fintype G]

namespace CurveData

variable (D : CurveData pairs ind n S disc h) (v : Inputs pairs)

include D v

/-- The product powers carry s separate site charges. The degree,
parameter slope and chart have already been fixed. -/
theorem independent (hi : IndexBound ind b₀) :
    ProductControl S disc h AllPoints n b₀ 0 := by
  intro X A y r a γ _ e
  have hc := cutoff D.strata D.fixedModels v.vojta hi D.positive D.disc_pos
  obtain ⟨u,hu,bad,K,d,N,C₁,hbad,p,hr⟩ := D.family (e.prepare D.disc_pos hc)
  have e' := e.shrink D.decomposition (fun _ _ => trivial) hu bad hbad
  let M := p.realize e'
  refine ⟨u,hu,d,N,C₁,?_⟩
  intro lam μ hl hlμ hμ s hs
  have hsp := e'.auxiliary p.cuts hr v.radial hl hlμ hμ
  obtain ⟨m⟩ := M.models s hs
  rw [add_zero]
  exact m.bound v.vojta hi D.positive hs D.disc_pos hc e'.large
    (fun k x hx => ⟨e'.bound k x hx,(e'.retained k x hx).2,M.onFibre k x hx⟩)
    hsp none (by simp)

variable [Nontrivial G]

theorem by_index (hi : ∀ τ, τ ≠ 1 → 0 < ind τ) :
    ProductControl S disc h AllPoints n (b ind) 0 :=
  D.independent v ⟨b_nonneg ind,b_cost hi⟩

theorem all_points (hi : ∀ τ, τ ≠ 1 → 0 < ind τ) :
    PointBound disc AllPoints (b ind) :=
  main_bound D.decomposition D.nonneg (b_nonneg _) (D.by_index v hi)

end CurveData
end BeyondBox.NewPoints
