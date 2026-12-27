module

public import BeyondBox.RankAssembly.Rational
public import BeyondBox.RankAssembly.Grid

/-!
# The fixed-rank law from geometric charts and lattice estimates
-/

@[expose] public section

noncomputable section

open Filter Finset Asymptotics Polynomial BeyondBox.TwistRank OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.RankAssembly


/-- The two bounded semialgebraic families to which one applies the planar
translate estimate of Barroero and Widmer. Both count unsieved lattice points. -/
structure Translates : Prop where
  slack : ∀ (f : ℤ[X]) (n : ℕ), 6 ≤ n → ∀ pos, RankSlack.BW f n pos
  binding : ∀ (f : ℤ[X]) (n : ℕ), 6 ≤ n → RankGrid.BW f n

namespace Packet

variable {E : Cubic} {r : ℕ} {pos : Bool} {K A : Type}
    {L : Charts E r pos K A} {c : ℝ} {s : Finset (Model E r pos)} {j : K × ℝ}
    (P : Packet L c s j)


variable [Nonempty P.J]

structure LocalInputs (P : Packet L c s j) [Nonempty P.J]
    (hL : L.shape = modelShape E r pos) (hc : 0 < c) : Prop where
  slack : P.Slack → P.RationalTests
  binding : ∀ h : ¬ P.Slack, P.Geometry hL hc h

theorem window (hE : E.discriminant ≠ 0) (hr : 2 ≤ r) (hL : L.shape = modelShape E r pos)
    (hc : 0 < c) (H : P.LocalInputs hL hc) (bw : Translates) (v : TruncatedHeightInequality) :
    Nonempty (WindowPlan (L.vectors c s j) (L.chart j.1).height j.2) := by
  refine ⟨P.plan ?_⟩
  by_cases h : P.Slack
  · exact P.from_slack hL hr hc v h (bw.slack _ _ (P.six hr) pos)
      (P.comparison hE (H.slack h))
  · exact P.from_binding hr v (bw.binding _ _ (P.six hr)) (H.binding h)

end Packet

open TwistKummer (compatiblePairs)

/-- Geometric data on the given cubic. Each occupied block carries its
primitive binary chart and its transported height tests. -/
structure Inputs (E : Cubic) (hE : E.discriminant ≠ 0) (n : ℕ) (pos : Bool)
    {c : ℝ} (hc : 0 < c) where
  K : Type
  A : Type
  atlas : Charts E (n+1) pos K A
  shape : atlas.shape = modelShape E (n+1) pos
  geometry : TwistKummer.Inputs compatiblePairs (E.good_short hE) (Fin n)
  transport : Transport (arithmeticHeight E hE) c atlas
  specialization : ∀ m, Specialization (arithmeticHeight E hE) m c
    (atlas.chart (atlas.key m)).twist (atlas.test m)
  surfaces : Comparisons compatiblePairs atlas
  parameters : ∀ s : Finset (Model E (n+1) pos), ∀ j, ∀ hj : j ∈ s.image (atlas.tag c),
    ∃ P : Packet atlas c s j, letI := P.occupied hj; P.LocalInputs shape hc

namespace Inputs

variable {E : Cubic} {hE : E.discriminant ≠ 0} {n : ℕ} [NeZero n] {pos : Bool}
    {c : ℝ} {hc : 0 < c} (H : Inputs E hE n pos hc)

def fixed (bw : Translates) : FixedInputs E hE n pos c where
  K := H.K
  A := H.A
  atlas := H.atlas
  shape := H.shape
  geometry := H.geometry
  transport := H.transport
  specialization := H.specialization
  surfaces := H.surfaces
  local_data := by
    intro v s j hj
    obtain ⟨P,hP⟩ := H.parameters s j hj
    let := P.occupied hj
    exact P.window hE (by have := NeZero.ne n; omega) H.shape hc hP bw v

include H in
theorem all_ranks (bw : Translates) (v : TruncatedHeightInequality) :
    let b := beta (modelShape E (n+1) pos) c
    (0 < b → ∃ a : ℝ, 0 < a ∧ ∃ δ : ℝ, 0 < δ ∧
      (fun X => R E hE (n+1) pos c X - a*X^b) =O[atTop] fun X => X^(b-δ)) ∧
    (b = 0 → ∀ ε : ℝ, 0 < ε → R E hE (n+1) pos c =O[atTop] fun X => X^ε) :=
  (H.fixed bw).all_ranks v hc

end Inputs
end BeyondBox.RankAssembly
