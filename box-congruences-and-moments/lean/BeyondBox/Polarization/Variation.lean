module

public import BeyondBox.Polarization.Volume

/-!
# One polarization for all nef directions, including zero mixed degree
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module
open scoped Classical

namespace BeyondBox.Polarization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {a : V →ₗ[ℝ] ℝ} {τ ε x : ℝ} {A B : V}

namespace Models

variable (P : Models V)

theorem vanishing (ha : P.Positive a) (hm : 0 < P.mass a)
    (hA : A ∈ P.normalized) (hB : B ∈ P.nef) (hz : P.power A B = 0) :
    a B = 0 := by
  have hb := ha B (P.included hB)
  refine le_antisymm (le_of_not_gt fun hh => ?_) hb
  have hp := ha A (P.included (P.ample_nef hA))
  let t := (a A + 1)/a B
  have h := P.morse A hA B hB t (by unfold t; positivity)
  rw [hz,mul_zero,sub_zero] at h
  have ht : 0 < P.vol (A-t • B) := zero_lt_one.trans_le h
  have hx := (mul_pos hm (Real.rpow_pos_of_pos ht (1/P.N))).trans_le (P.lower ha hm _ ht)
  rw [map_sub,map_smul,smul_eq_mul,show t*a B = a A+1 from div_mul_cancel₀ _ hh.ne'] at hx
  linarith

theorem both (ha : P.Positive a) (hm : 0 < P.mass a) (hA : A ∈ P.normalized)
    (hB : B ∈ P.nef) (hs : 0 < P.power A B) (hx : 0 < x) (hx' : P.N*x < 1) :
    P.mass a * (1+P.N*x)^(1/P.N) ≤ a A + (x / P.power A B) * a B ∧
    P.mass a * (1-P.N*x)^(1/P.N) ≤ a A - (x / P.power A B) * a B := by
  have ht := div_pos hx hs
  have h₁ := P.binomial A hA B hB _ ht.le
  have h₂ := P.morse A hA B hB _ ht.le
  rw [mul_assoc,div_mul_cancel₀ _ hs.ne'] at h₁ h₂
  have hN := P.dim
  have hp : 0 < 1 + P.N*x := by positivity
  have hn := sub_pos.mpr hx'
  have aux (Y : V) {z : ℝ} (hz : 0 < z) (hv : z ≤ P.vol Y) :
      P.mass a * z^(1/P.N) ≤ a Y :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.le hv (by positivity : 0 ≤ 1/P.N))
      hm.le).trans (P.lower ha hm Y (hz.trans_le hv))
  constructor
  · simpa using aux _ hp h₁
  simpa using aux _ hn h₂

end Models

end BeyondBox.Polarization
