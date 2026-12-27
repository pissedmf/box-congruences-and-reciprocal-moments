module

public import BeyondBox.TwistExtended.Frame
public import BeyondBox.TwistExtended.Upper
public import BeyondBox.TwistLong.Main
public import BeyondBox.TwistMinimum.Main
public import BeyondBox.TwistProjection.Main

/-!
# The extended one-point asymptotic with the same arithmetic coefficient
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open scoped Topology

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0)
  (F : Dedekind (colors hd).r (colors hd).bad)
  (P : TwistLong.Presentation A B) (v : TruncatedHeightInequality) {α : ℝ}

include P v in
theorem extended_input (ha : 0 < α) (hb : α ≤ 1/8) :
    Nonempty (SieveData A B (J A B) (shortConstant hd F) α true) :=
  long_input hd F ha hb (TwistMinimum.planar A B)
    (fun _ hη => TwistLong.minima hd hη) (TwistLong.box hd P v)

include P v in
theorem extended_directional (ha : 0 < α) (hb : α ≤ 1/8) :
    Tendsto (fun X => countA A B α X / mainScale (factorCount A B + 1) X) atTop
      (𝓝 ((branchCount A B : ℝ) * shortConstant hd F *
        poly (factorCount A B + 1) (branchCount A B) (4 * α))) := by
  obtain ⟨s⟩ := extended_input hd F P v ha hb
  have hm := directional_limit ha hb (SieveData.complete hd s)
  rwa [J_card] at hm

include P v in
theorem actual_extended_one_point (D : TwistProjection.PairData hd α)
    (ha : 0 < α) (hb : α ≤ 1/8) :
    Tendsto (fun X => countN A B α X / predicted A B (shortConstant hd F) α X)
      atTop (𝓝 1) := by
  obtain ⟨s⟩ := extended_input hd F P v ha hb
  exact extended_one_point hd (J_card A B) s (D.input v ha) ha hb

end BeyondBox.TwistExtended
