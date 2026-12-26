module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Uniform two-sided variation of the volume root
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Classical

namespace BeyondBox.Polarization

variable {N ε : ℝ}

def root (N c x : ℝ) := (1 + N*c*x) ^ (1/N)

theorem derivative (hN : 0 < N) (c : ℝ) : HasDerivAt (root N c) c 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul (N*c)).const_add 1).rpow_const
    (p := 1/N) (Or.inl (by simp))
  unfold root
  simpa [show N*c*N⁻¹ = c by field_simp] using h

theorem eventually_root (hN : 0 < N) (he : 0 < ε) (c : ℝ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 1 + (c-ε)*x ≤ root N c x := by
  have h := (hasDerivAt_iff_tendsto_slope.mp (derivative hN c)).mono_left (nhdsGT_le_nhdsNE _)
  filter_upwards [(tendsto_order.mp h).1 (c-ε) (by linarith),self_mem_nhdsWithin]
    with x hx hp
  rw [slope_def_field,sub_zero,show root N c 0 = 1 by simp [root]] at hx
  have hl := (lt_div_iff₀ (show 0 < x from hp)).mp hx
  linarith

theorem step (hN : 0 < N) (he : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ N*x < 1 ∧
      1+(1-ε)*x ≤ (1+N*x)^(1/N) ∧ 1-(1+ε)*x ≤ (1-N*x)^(1/N) := by
  have h : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/N :=
    (eventually_lt_nhds (by positivity : (0:ℝ) < 1/N)).filter_mono nhdsWithin_le_nhds
  have h₀ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x,⟨⟨hx,hx'⟩,h₁⟩,h₂⟩ := (((h₀.and h).and
    (eventually_root hN he 1)).and (eventually_root hN he (-1))).exists
  refine ⟨x,hx,by rw [mul_comm];exact (lt_div_iff₀ hN).mp hx',?_,?_⟩
  · simpa [root] using h₁
  rw [show 1-(1+ε)*x = 1+(-1-ε)*x by ring]
  simpa [root,sub_eq_add_neg] using h₂

end BeyondBox.Polarization
