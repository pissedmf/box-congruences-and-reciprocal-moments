module

public import BeyondBox.TwistExtended.Table
public import BeyondBox.TwistExtended.Exclude

/-!
# Ordinary-row estimates and uniqueness
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0)
  (F : Dedekind (colors hd).r (colors hd).bad)
  {α η X C E : ℝ} (G₀ : CensusData ((colors hd).labels hd F) α η X C E)
  (hη : 0 < η) (hm : Margins true α η X (X^(lossExp η))) (hP : Sharp A B η X)

theorem regular_rows :
    Regular hd X ((rows hd F G₀ hη hm hP).ordinary (lam hd)) := by
  let W := rows hd F G₀ hη hm hP
  have data (x : Item hd) (hx : x ∈ W.ordinary (lam hd)) :=
    W.mem_retained.mp (mem_filter.mp hx).1
  have hr (x : Item hd) (hx : x ∈ W.ordinary (lam hd)) :
      x.2.2 ∈ (colors hd).lift x.1 x.2.1 := (data x hx).2.2
  refine ⟨fun x hx => (colors hd).lift_spec (hr x hx),
    fun x hx => small hd F hη hm (data x hx).1 (data x hx).2.1, ?_, ?_⟩
  · intro x hx y hy he
    exact recover hd (hr x hx) (hr y hy) he
  · intro x hx v hn hv hh
    exact ordinary_nonzero hd F (hr x hx) (mem_filter.mp hx).2 hn hv hh

theorem minimum_lower (x) (hx : x ∈ (rows hd F G₀ hη hm hP).retained) : 1 ≤ lam hd x := by
  have hr := (colors hd).lift_spec ((rows hd F G₀ hη hm hP).mem_retained.mp hx).2.2
  exact TwistLong.one_le hr.1 hr

end BeyondBox.TwistExtended
