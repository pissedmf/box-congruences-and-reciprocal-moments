module

public import BeyondBox.TwistParameters.SlackFamily
public import BeyondBox.TwistParameters.Model
public import BeyondBox.TwistParameters.Transport

/-!
# The two alternatives for a family of transported tuples
-/

@[expose] public section

noncomputable section

open Finset Real Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistParameters

/-- One slack tuple suffices. In the binding case retain the entire
finite union of tuples through the sampled maximum of minima. -/
inductive Reduction {V : Type} (accepted : ℝ → Finset V) (height : V → ℝ)
    (β : ℝ) : Prop where
  | slack {I : Type} {F : Form V} {u : V → I → ℝ} {c : ℝ}
      (L : SlackFamily F accepted u c β) (hh : F.height = height)
  | binding {I J Ω : Type} [Fintype I] [Fintype J] [Nonempty J] [MeasurableSpace Ω]
      {F : Form V} {d : Degrees J I} {u : V → J → I → ℝ} {c : ℝ}
      {U : Binding Ω F d accepted u c β} {S : Binding.Samples U}
      (M : Binding.Model S) (G : M.Grids) (hh : F.height = height)

namespace Reduction

variable {V A : Type} {accepted : ℝ → Finset V} {height : V → ℝ} {β : ℝ}
  {out : ℝ → Finset A} {H : A → ℝ} (D : Reduction accepted height β)

include D in
theorem data : ∃ W : ParameterData accepted height β, ∀ v, 0 < W.part v := by
  cases D with
  | @slack I F u c L hh =>
    subst height
    exact ⟨L.parameters, F.nonzero⟩
  | @binding I J Ω _ _ _ _ F d u c U S M G hh =>
    subst height
    exact ⟨M.parameters G, F.nonzero⟩

include D in
theorem windows : Nonempty (ParameterData accepted height β) := by
  obtain ⟨W, _⟩ := D.data
  exact ⟨W⟩

include D in
theorem transport (f : V → A) (hf : Function.Injective f)
    (hh : ∀ v, H (f v) = height v) (B : Finset A)
    (he : ∀ᶠ X in atTop, ∀ x, x ∉ B → (x ∈ out X ↔ x ∈ (accepted X).image f)) :
    Nonempty (ParameterData out H β) := by
  obtain ⟨W, hp⟩ := D.data
  exact ⟨Relabel.transport W hp hf hh B he⟩

end Reduction


end BeyondBox.TwistParameters
