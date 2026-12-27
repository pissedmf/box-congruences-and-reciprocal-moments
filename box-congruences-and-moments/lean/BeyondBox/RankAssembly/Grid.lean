module

public import BeyondBox.RankAssembly.Phase
public import BeyondBox.RankGrid.Main

/-!
# Binding grids on an occupied equal-rate block
-/

@[expose] public section

noncomputable section

open Real MeasureTheory BeyondBox.TwistRank BeyondBox.TwistParameters BeyondBox.GranvilleCount OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.RankAssembly.Packet

variable {E : Cubic} {r : ℕ} {pos : Bool} {K A : Type}
    {L : Charts E r pos K A} {c : ℝ} {s : Finset (Model E r pos)} {j : K × ℝ}
    (P : Packet L c s j)


variable [Nonempty P.J] {hL : L.shape = modelShape E r pos} {hc : 0 < c}
    {h : ¬ P.Slack}

/-- The angular and profinite measures, their fixed chart laws and local
duplication data. This includes no count of arithmetic vectors. -/
inductive Geometry (P : Packet L c s j) [Nonempty P.J]
    (hL : L.shape = modelShape E r pos) (hc : 0 < c) (h : ¬ P.Slack) : Prop where
  | intro {U Y W : Type} [Fintype W] [MeasurableSpace Y] [MeasurableSpace U]
      {σ : Measure Y} {ν : Measure U} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
      {G : RankGrid.Angular σ} {R : RankGrid.Local ν}
      {T : LocalSystem (Y × U) W (P.degrees hL hc h) P.point}
      (C : P.Cells G R T)

theorem from_binding (hr : 2 ≤ r) (v : TruncatedHeightInequality) (bw : RankGrid.BW P.f P.n)
    (g : P.Geometry hL hc h) : Reduction P.accepted Binary.H j.2 := by
  cases g with
  | @intro U Y W _ _ _ σ ν _ _ G R T C =>
    have p : RankGrid.Density P.f P.n pos := (Binary.conditional (P.six hr) P.models v).density
    obtain ⟨S,Z,M,⟨Q⟩,hμ,hZ⟩ := P.polar_model hr p C
    obtain ⟨H⟩ := RankGrid.grids M R σ hμ hZ Q P.lower P.upper (complex_simple P.simple) bw
    exact Reduction.binding M H rfl

end BeyondBox.RankAssembly.Packet
