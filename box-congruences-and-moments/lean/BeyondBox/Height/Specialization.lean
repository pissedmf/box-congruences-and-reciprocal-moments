module

public import BeyondBox.Height.Truncation
public import BeyondBox.Joint.Height
public import BeyondBox.Sparse.Family

/-!
# Heights of determinant lines on specializations

The scaled subspace in the digit lattice may vary with the arithmetic
point. Every generic subspace defined over the fixed field has to admit
frames with a constant independent of that point.
-/

@[expose] public section

noncomputable section

open Filter BoxMoments Asymptotic Geometry BeyondBox.Sparse BeyondBox.Polarization
open scoped Classical

namespace BeyondBox.Height

variable {ι J κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype κ]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (ι → ℕ)} {K N r : ℕ} {n : J → ℕ} {θ : J → ℝ} {b : ι → J}
  {C δ σ : ℝ} {ρ : ℚ} {pairs : Datum → Prop}

structure Inputs (D W : J → Type*) where
  S : Scale
  [prime : ∀ i, Fact (S.N i).Prime]
  g : ℕ → ∀ j, Widths (D j)
  size : ∀ i j d, (g i j).side d ≤ S.N i
  a : ∀ i, Maps D W (S.N i)
  start : ∀ i, Values W (S.N i)

attribute [instance] Inputs.prime

namespace Inputs

variable (X : Inputs D W)

def cap (D : Type*) [Fintype D] :=
  Cut.geometric (Fintype.card D) * Cut.threshold (Fintype.card D) (Fintype.card D)

def Controlled (θ : J → ℝ) :=
  ∀ i j U, IsZLattice ℝ ((X.g i j).lattice U) →
    (X.g i j).score U (X.a i j) (θ j) ≤ cap (D j)

omit [Fintype J] [∀ j, Fintype (D j)] [∀ j, Fintype (W j)] in
theorem growing : Tendsto (fun i => Real.log (X.S.N i)) (U : Filter ℕ) atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr X.S.eventually))

end Inputs

variable {X : Inputs D W} {Y : System Λ b θ K N r n δ} {Ω : Type*} {l : Filter Ω}
  {idx : Ω → ℕ} {h : Y.Class → Ω → ℝ}

structure Specializes (X : Inputs D W) (Y : System Λ b θ K N r n δ)
    (l : Filter Ω) (idx : Ω → ℕ) (h : Y.Class → Ω → ℝ) : Prop where
  large : Tendsto idx l U
  heights : Rules Y.models l (fun z => Real.log (X.S.N (idx z))) h
  action : ∀ j, ∀ γ ∈ Y.symmetries, ∀ V, Same l
    (h ((Y.bundle j).det (Slope.conjugate γ V))) (h ((Y.bundle j).det V))
  frames : ∀ j V, Slope.Defined Y.symmetries V → ∃ E : ℝ, ∀ᶠ z in l,
    Nonempty (Joint.Frames (X.g (idx z) j) (X.a (idx z) j) (θ j)
      (h ((Y.bundle j).det V) z) E)

omit [DecidableEq ι] in
theorem Specializes.bounded (H : Specializes X Y l idx h) (hd : X.Controlled θ)
    (hp : ∀ j, 0 ≤ θ j) (j) (V) (hv : Slope.Defined Y.symmetries V) :
    ∃ B : ℝ, ∀ᶠ z in l, h ((Y.bundle j).det V) z ≤ B := by
  obtain ⟨E,hE⟩ := H.frames j V hv
  refine ⟨E + Real.log (Inputs.cap (D j)),?_⟩
  filter_upwards [hE] with z hz
  obtain ⟨A⟩ := hz
  exact A.bounded (hp j) (hd _ _)

end BeyondBox.Height
