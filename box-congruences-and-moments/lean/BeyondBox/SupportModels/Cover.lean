module

public import BeyondBox.SupportModels.MainClass
public import BeyondBox.SupportModels.Gauge
public import BeyondBox.SupportModels.Div
public import BeyondBox.SupportModels.Saturation
public import BeyondBox.SupportModels.Reduced
public import BeyondBox.SupportModels.Descent

/-!
# The geometric data on a simultaneous root cover
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open BeyondBox.BaseCase BeyondBox.Sparse BeyondBox.Height

/-- Numerical input on all higher models. All divisor classes belong to the
same real vector space. -/
structure AmbientData {J : Type*} (n : J → ℕ) where
  C : Type
  [add : AddCommGroup C]
  [moduleV : Module ℝ C]
  models : Polarization.Models C
  difference : ∀ X, ∃ U ∈ models.nef, ∃ V ∈ models.nef, X = U - V
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  group : Set (F ≃+* F)
  raw : ∀ j, Saturation.BundleData models F (n j)

attribute [instance] AmbientData.add AmbientData.moduleV AmbientData.field AmbientData.charZero

def AmbientData.E {J : Type*} {n : J → ℕ} (Y : AmbientData n) (j : J) :=
  (Y.raw j).bundle Y.group

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {K N r : ℕ} {δ σ : ℝ}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop} {R : Relative.Resolution pairs G}

/-- A geometric restriction input for the prescribed bundles and divisor class.
No uniformity of restrictions across different supports is needed. -/
structure Cover (L : Layout ι W Λ) (B : Base V) {G : B.Chart r (L.Slots D)}
    (R : Relative.Resolution pairs G) (θ : J → ℝ) (K N : ℕ) where
  coordinates : Relative.Coordinates R.B
  ideals : Congruence.Ideals L B R coordinates K N
  ambient : AmbientData (Layout.rank D W)
  H : Machine R ambient.models
  curves : Restrict.Curves ideals H ambient.E θ
  permutation : ∀ j, ∀ γ ∈ ambient.group, ∀ U,
    ∃ c : ℝ, ∀ᶠ z in ordinary G, ∃ τ : Equiv.Perm (Fin H.degree), ∀ i,
      |H.height ((ambient.E j).det (Slope.conjugate γ U)) z i -
        H.height ((ambient.E j).det U) z (τ i)| ≤ c
  normal : NormalData G.M.R ambient.F ambient.group
  rational : ∀ j k, ∀ M : Matrix (Fin (Layout.rank D W j)) (Fin k) G.M.R,
    ∃ c : ℝ, 0 ≤ c ∧ ∃ bad : Finset ℕ, ∀ᶠ z in ordinary G,
      LinearIndependent ℚ (M.map z.f.val).col → ∀ p : ℕ, p.Prime →
      p ∉ bad → ∀ g : Widths (D j), Nonempty
        (Local.Gauge g (Local.width z.x j) (Local.linear L z.c j) p (θ j)
          (ideals.corrected.norm p z) (H.height ((ambient.E j).det (normal.descends.space M)) z) bad c)

namespace Cover

variable (Y : Cover L B R θ K N)

omit [∀ j, DecidableEq (D j)] in
theorem metric (j : J) (U : Slope.Space Y.ambient.F (Fin (Layout.rank D W j)))
    (hu : Slope.Defined Y.ambient.group U) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ bad : Finset ℕ, ∀ᶠ z in ordinary G, ∀ p : ℕ, p.Prime →
      p ∉ bad → ∀ g : Widths (D j), Nonempty
        (Local.Gauge g (Local.width z.x j) (Local.linear L z.c j) p (θ j)
          (Y.ideals.corrected.norm p z) (Y.H.height ((Y.ambient.E j).det U) z) bad c) := by
  obtain ⟨k,M,rfl,w,hw⟩ := Y.normal.descends.basis hu
  obtain ⟨c,hc,bad,he⟩ := Y.rational j k M
  refine ⟨c,hc,bad,?_⟩
  filter_upwards [he,specialize G hw] with z hz h
  exact hz h

def system (δ : ℝ) : Polarization.System L.Γ L.b θ K N r (Layout.rank D W) δ where
  Class := Y.ambient.C
  models := Y.ambient.models
  FieldOver := Y.ambient.F
  symmetries := Y.ambient.group
  bundle := Y.ambient.E
  main := Y.H.principal Y.coordinates Y.ideals.Z (Height.weight ι δ)
  difference := Y.ambient.difference _
  curves := Restrict.restriction Y.curves δ

end Cover

end BeyondBox.SupportModels
