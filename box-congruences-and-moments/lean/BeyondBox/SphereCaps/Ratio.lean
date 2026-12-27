module

public import BeyondBox.SphereCaps.Form
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Limiting ratio for the diagonal discrepancy
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace BeyondBox.SphereCaps

/-- The anticanonical degree divided by the smooth blowup coefficient. -/
theorem ratio_limit :
    Tendsto (fun t : ℕ => ((t : ℝ)+2)/(2*t-3)) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun t : ℕ => 2*(t : ℝ)-3) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((b+3)/2))] with n hn
    change (b+3)/2 ≤ (n : ℝ) at hn
    linarith
  have ht : Tendsto (fun t : ℕ => (1 : ℝ)/2 + (7/2)/(2*t-3)) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)/2)).add
      ((tendsto_const_nhds (x := (7 : ℝ)/2)).div_atTop h)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with t ht'
  have ht'' : (2 : ℝ) ≤ t := by exact_mod_cast ht'
  have hd : 2*(t : ℝ)-3 ≠ 0 := by linarith
  field_simp
  ring

end BeyondBox.SphereCaps
