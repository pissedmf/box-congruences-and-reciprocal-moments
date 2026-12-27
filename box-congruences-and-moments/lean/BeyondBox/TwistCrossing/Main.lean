module

public import BeyondBox.TwistCrossing.Family
public import BeyondBox.CrossModuli.Main
public import BeyondBox.CrossDistribution.Main
public import BeyondBox.CrossCensus.Main
public import BeyondBox.CrossLarge.Main
public import BeyondBox.CrossExceptional.Main
public import BeyondBox.TwistCrossing.Transfer

/-!
# New qualifying twists above the determinant threshold
-/

@[expose] public section

noncomputable section

open Filter Finset OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistCrossing

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic BeyondBox.CrossOutput
open scoped Topology

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0)
  (M : TwistLong.Presentation A B) (v : TruncatedHeightInequality)
  (F : CrossModuli.MeanData hd)
  (E : CrossDistribution.ErdosTuran) (W : CrossDistribution.Weyl)
  {α₁ α₂ : ℝ}

include M v F E W

theorem crossing (ha : 1 / 8 ≤ α₁) (hab : α₁ < α₂) (hb : α₂ ≤ 0.1252) :
    CrossingData A B α₁ α₂ (factorCount A B - 1) := by
  have hdist (P : ℕ) (hp : 0 < P) : CrossDistribution.Distribution (K A B) P :=
    CrossDistribution.distribution E W (K_pos A B) hp
  obtain ⟨L, hmod, hreg⟩ :=
    ((CrossModuli.supply hd F).and
      (CrossCensus.census hdist hd (one_le_K A B))).exists
  have hp : 0 < primorial L := primorial_pos L
  obtain ⟨d, hd', hs⟩ := hmod
  refine assemble ha hab hb hp hd' ?_
  filter_upwards [hs, hreg, CrossLarge.losses hd M v,
    CrossExceptional.groups_eventually hd M v (one_le_K A B) hp]
    with t ht hr hl hg
  intro s he
  exact ⟨ht s he, hr s he, hl s he (primorial L), hg s he⟩

/-- Synthesis line 2765. The difference counts distinct positive
squarefree twists which qualify for the first time in the interval. -/
theorem gain (D : PairGeometry hd)
    (ha : 1 / 8 ≤ α₁) (hab : α₁ < α₂) (hb : α₂ ≤ 0.1252) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ X in atTop,
      u * mainScale (factorCount A B + 1) X ≤ countN A B α₂ X - countN A B α₁ X :=
  gain_of_crossing D v ha hab hb (crossing hd M v F E W ha hab hb)

/-- Whenever both normalized counts have limits, the higher threshold
has strictly larger leading coefficient. Existence of such limits
above 1/8 remains separate. -/
theorem strict (D : PairGeometry hd)
    (ha : 1 / 8 ≤ α₁) (hab : α₁ < α₂) (hb : α₂ ≤ 0.1252)
    {c₁ c₂ : ℝ}
    (h₁ : Tendsto (fun X => countN A B α₁ X / mainScale (factorCount A B + 1) X)
      atTop (𝓝 c₁))
    (h₂ : Tendsto (fun X => countN A B α₂ X / mainScale (factorCount A B + 1) X)
      atTop (𝓝 c₂)) : c₁ < c₂ :=
  separated_limits h₁ h₂ (gain hd M v F E W D ha hab hb)

end BeyondBox.TwistCrossing
