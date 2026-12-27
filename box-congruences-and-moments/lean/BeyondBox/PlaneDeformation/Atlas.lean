module

public import BeyondBox.PlaneDeformation.Spread

/-!
# The simultaneous test curve for the two plane bundles
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Asymptotic Geometry Support SupportModels Principal

variable {D : Index → Type} [∀ i, Fintype (D i)] {d E N r : ℕ}
  {S : Scale} {V : Fibre S (Σ i, D i)} {B : SupportModels.Base V}
  {G : B.Chart r (Slots D d)} {pairs : FixedPair → Prop}
  {R : Relative.Resolution pairs G} {T : Relative.Coordinates R.B}
  {I : Ideals R E N} {θ μ : Index → ℝ} {n : Index → ℕ} {δ : ℝ}
  {C : Type} [AddCommGroup C] [Module ℝ C] {P : Polarization.Models C}
  {M : Machine R P} {z : ℝ} {X : C}

open PlaneEstimate

def rank (D : Index → Type) [∀ i, Fintype (D i)] (i : Index) :=
  Fintype.card (D i) + 1

def onDigit (q : Slots D d → ℤ) (i : Index) (x : D i → ℤ) (_ : Unit) := linear q i x

/-- Higher-model data, integral lattices for rational specializations,
and the unmarked reductions. The contacts use the corrected divisor
from precisely the same lists of generators as the finite metric. -/
structure Atlas {G : B.Chart r (Slots D d)} (R : Relative.Resolution pairs G)
    (θ : Index → ℝ) (E N : ℕ) where
  T : Relative.Coordinates R.B
  I : Ideals R E N
  ambient : AmbientData (rank D)
  H : Machine R ambient.models
  curves : ∀ X ∈ ambient.models.normalized, ∃ z : ℝ, 0 < z ∧
    ∃ μ : Index → ℝ, Polarization.Realizes ambient.E X z μ ∧
      Restriction.Reductions I T H X z (rank D) θ μ
  permutation : ∀ j, ∀ γ ∈ ambient.group, ∀ U,
    ∃ c : ℝ, ∀ᶠ z in ordinary G, ∃ τ : Equiv.Perm (Fin H.degree), ∀ i,
      |H.height ((ambient.E j).det (Slope.conjugate γ U)) z i -
        H.height ((ambient.E j).det U) z (τ i)| ≤ c
  normal : NormalData G.M.R ambient.F ambient.group
  rational : ∀ j k, ∀ M : Matrix (Fin (rank D j)) (Fin k) G.M.R,
    ∃ c : ℝ, 0 ≤ c ∧ ∃ bad : Finset ℕ, ∀ᶠ z in ordinary G,
      LinearIndependent ℚ (M.map z.f.val).col → ∀ p : ℕ, p.Prime →
      p ∉ bad → ∀ g : Widths (D j), Nonempty
        (Local.Gauge g (Local.width z.x j) (onDigit z.c j) p (θ j)
          (I.corrected.norm p z) (H.height ((ambient.E j).det (normal.descends.space M)) z) bad c)

namespace Atlas

variable (Y : Atlas R θ E N)

theorem frames (j : Index) (U : Slope.Space Y.ambient.F (Fin (rank D j)))
    (hu : Slope.Defined Y.ambient.group U) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ bad : Finset ℕ, ∀ᶠ z in ordinary G, ∀ p : ℕ, p.Prime →
      p ∉ bad → ∀ g : Widths (D j), Nonempty
        (Local.Gauge g (Local.width z.x j) (onDigit z.c j) p (θ j)
          (Y.I.corrected.norm p z) (Y.H.height ((Y.ambient.E j).det U) z) bad c) := by
  obtain ⟨k,M,rfl,w,hw⟩ := Y.normal.descends.basis hu
  obtain ⟨c,hc,bad,he⟩ := Y.rational j k M
  refine ⟨c,hc,bad,?_⟩
  filter_upwards [he,SupportModels.specialize G hw] with z hz h
  exact hz h

def mainClass (δ : ℝ) := Y.H.principal Y.T Y.I.Z (Height.weight Index δ)

theorem positive (Q : Settings d θ δ) (Y : Atlas R θ Q.E Q.N)
    (a : Y.ambient.C →ₗ[ℝ] ℝ) (ha : Y.ambient.models.Positive a)
    (hi : ∀ j, (Y.ambient.E j).Invariant a) (hf : ∀ j, (Y.ambient.E j).Test a) :
    0 ≤ a (Y.mainClass δ) := by
  by_contra! hn
  obtain ⟨X,hX,h⟩ := Polarization.negative ha hn (Y.ambient.difference _) hi hf r
  obtain ⟨z,hz,μ,hm,hr⟩ := Y.curves X hX
  exact (h z hz μ hm).not_ge (Restriction.nonnegative Q Y.I hr)

end Atlas

end BeyondBox.PlaneDeformation
