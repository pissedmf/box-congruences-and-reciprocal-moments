module

public import BeyondBox.TwistFrames.Frame

/-!
# The one-point count from the quartic and its Dedekind data
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open TwistCensus.Branch
open scoped Topology

variable {A B : ℤ} (hd : 4*A^3 + 27*B^2 ≠ 0)
  (F : TwistEuler.Dedekind (colors hd).r (colors hd).bad) {α : ℝ}

/-- The same positive coefficient is used at every threshold. -/
def shortConstant : ℝ :=
  volume.real (quarticDomain A B) * ((colors hd).model hd F).ca / (2 * branchCount A B)

theorem short_inputs : ShortInputs A B (shortConstant hd F) (J A B) := by
  intro t ht hu
  obtain ⟨C,E,hC,h⟩ := (colors hd).eventual_frames hd F ht hu
  refine ⟨{
    P := TwistEuler.P (factorCount A B) (colors hd).bad
    V := Vec
    W := Root
    countable := inferInstance
    T := (colors hd).model hd F
    normal := ?_
    short := fun _ => hu
    C := C
    E := E
    z := z
    pos := hC
    primitive := z_range
    height := H
    square := fun v => (sq A B v:ℝ)
    box := by simp
    frames := h
  }⟩
  have hb : 0 < branchCount A B := Nat.succ_pos _
  unfold shortConstant
  rw [mul_div_cancel₀ _ (by positivity)]

theorem shortConstant_pos : 0 < shortConstant hd F :=
  positive_constant hd (short_inputs hd F)

theorem actual_directional (ha : 0 < α) (hb : α ≤ 1/88) :
    Tendsto (fun X => countA A B α X / mainScale (factorCount A B + 1) X) atTop
      (𝓝 ((branchCount A B : ℝ) * shortConstant hd F *
        poly (factorCount A B + 1) (branchCount A B) (4 * α))) :=
  short_directional hd (J_card A B) (short_inputs hd F) ha hb

theorem actual_short_one_point (hs : UniformSurfaceBound) (ha : 0 < α) (hb : α ≤ 1/88) :
    Tendsto (fun X => countN A B α X / predicted A B (shortConstant hd F) α X)
      atTop (𝓝 1) :=
  short_one_point hd (J_card A B) hs (short_inputs hd F) ha hb

include F in
theorem actual_cubic_scale_divergence (hs : UniformSurfaceBound) (ha : 0 < α) :
    Tendsto (fun X => countN A B α X / mainScale (factorCount A B) X) atTop atTop :=
  cubic_scale_divergence hd (J_card A B) hs (short_inputs hd F) ha

end BeyondBox.TwistFrames
