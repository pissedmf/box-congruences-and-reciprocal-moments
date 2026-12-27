module

public import BeyondBox.NewPoints.Path
public import BeyondBox.NewPoints.Transfer

/-!
# From fixed-family model construction to the curve data
-/

@[expose] public section

noncomputable section

open Filter Finset BoxMoments.Geometry BeyondBox.MovingSupports BeyondBox.NewDiscriminant
open scoped Classical

namespace BeyondBox.NewPoints

variable {P Y G : Type} [Group G] {S : SupportSystem P Y} {h : P → ℝ}
  {disc : P → ℕ} {X : ℕ → ℝ} {A : ℕ → Finset P}
  {y : ℕ → Y} {r n B : ℕ} {pairs : FixedPair → Prop} {ind : G → ℕ}

theorem Prepared.subsequence (e : Prepared S X A y h r) {u : ℕ → ℕ} (hu : StrictMono u) :
    Prepared S (X ∘ u) (A ∘ u) (y ∘ u) h r := by
  obtain ⟨B,hB⟩ := e.support
  obtain ⟨C,hC,hs⟩ := e.height
  exact ⟨e.positive,e.tends.comp hu.tendsto_atTop,fun i => e.large (u i),
    ⟨B,fun i => hB (u i)⟩,fun i => e.belongs (u i),⟨C,hC,hu.tendsto_atTop.eventually hs⟩,
    e.escape.subsequence hu⟩

/-- At fixed support degree and dimension a geometric presentation is
needed only on a dense sequence in one Grassmannian. The logarithmic
height scale for this family is supplied by the minor estimate. -/
structure FamilyModels (pairs : FixedPair → Prop) (ind : G → ℕ) (n : ℕ)
    (S : SupportSystem P Y) (disc : P → ℕ) (h : P → ℝ) (B r : ℕ) where
  J : Type
  Z : Type
  [finite : Fintype J]
  veronese : Veronese S h B r J Z
  present : ∀ {X A y d hd}, Prepared S X A y h r → (∀ i, S.degree (y i) ≤ B) →
    ∀ p : Path veronese X A y d hd,
      ∃ (bad : ℕ → Set P) (K N : ℕ),
        (∀ᶠ i in atTop, S.Cover (y i) K (bad i)) ∧
        ∃ m : Presentation pairs ind S X (restrictTo A id bad) y h disc r n
          ((veronese.parameter d hd).dim p.z) N p.slope,
          m.H = p.scale ∧ SmoothCharts X (restrictTo A id bad) m.F

/-- A stronger geometric interface. The family hypotheses are supplied
independently at each fixed degree bound and positive dimension. -/
structure CurveGeometry (pairs : FixedPair → Prop) (ind : G → ℕ) (n : ℕ)
    (S : SupportSystem P Y) (disc : P → ℕ) (h : P → ℝ) where
  positive : 0 < n
  disc_pos : ∀ x, 0 < disc x
  nonneg : ∀ x, 0 ≤ h x
  decomposition : S.Decomposition
  strata : Strata P
  fixedModels : ∀ z, 0 < strata.dimension z → strata.integral z →
    Nonempty (Single pairs ind n (strata.dimension z) disc h (strata.generic z))
  families : ∀ B r, 0 < r → Nonempty (FamilyModels pairs ind n S disc h B r)

def CurveGeometry.data (g : CurveGeometry pairs ind n S disc h) :
    CurveData pairs ind n S disc h where
  positive := g.positive
  disc_pos := g.disc_pos
  nonneg := g.nonneg
  decomposition := g.decomposition
  strata := g.strata
  fixedModels := g.fixedModels
  family := by
    intro X A y r e
    obtain ⟨B,hB⟩ := e.support
    obtain ⟨M⟩ := g.families B r e.positive
    let := M.finite
    obtain ⟨u,d,hd,hu,⟨p⟩⟩ := M.veronese.select e fun i => ⟨(hB i).2,(hB i).1⟩
    obtain ⟨bad,K,N,hbad,m,_,hs⟩ := M.present (e.subsequence hu) (fun i => (hB (u i)).2) p
    exact ⟨u,hu,bad,K,_,N,p.slope,hbad,m,hs⟩

end BeyondBox.NewPoints
