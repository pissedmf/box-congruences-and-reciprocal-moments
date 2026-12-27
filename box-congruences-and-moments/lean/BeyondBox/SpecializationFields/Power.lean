module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Power bounds at the height and discriminant scales
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical Topology

namespace BeyondBox.SpecializationFields

def Upper (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, f x ≤ C * x ^ a

def Lower (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ f x

def Expansion (f : ℝ → ℝ) (c a e : ℝ) : Prop :=
  Upper (fun x => |f x - c * x ^ a|) e

variable {f g : ℝ → ℝ} {a b c e : ℝ}

theorem Upper.mono (h : Upper f a) (hfg : ∀ᶠ x : ℝ in atTop, g x ≤ f x) :
    Upper g a := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,(hfg.and h).mono fun _ hx => hx.1.trans hx.2⟩

theorem Upper.weaken (h : Upper f a) (he : a ≤ b) : Upper f b := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1 : ℝ)] with x hx hx'
  exact hx.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx' he) hC)

theorem Upper.add (hf : Upper f a) (hg : Upper g a) :
    Upper (fun x => f x + g x) a := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,k] with x hx hy
  rw [add_mul]
  exact add_le_add hx hy

theorem Upper.mul (h : Upper f a) (hc : 0 ≤ c) :
    Upper (fun x => c * f x) a := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨c*C,mul_nonneg hc hC,?_⟩
  filter_upwards [h] with x hx
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx hc

theorem Upper.const (hc : 0 ≤ c) (ha : 0 ≤ a) :
    Upper (fun _ => c) a := by
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact le_mul_of_one_le_right hc (one_le_rpow hx ha)

theorem Upper.power (hf : Upper f a) (hb : 0 < b) :
    Upper (fun X => f (X ^ (1 / b))) (a / b) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_rpow_atTop (one_div_pos.mpr hb)).eventually h,
    eventually_ge_atTop (0 : ℝ)] with X hx hp
  rw [show a / b = 1 / b * a by ring, rpow_mul hp]
  exact hx

theorem Expansion.power (hf : Expansion f c a e) (hb : 0 < b) :
    Expansion (fun X => f (X ^ (1 / b))) c (a / b) (e / b) := by
  apply (Upper.power hf hb).mono
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hx
  rw [show a / b = 1 / b * a by ring, rpow_mul hx]

theorem Expansion.upper (hf : Expansion f c a e) (he : e ≤ a) (hc : 0 ≤ c) :
    Upper f a := by
  obtain ⟨D,hD,h⟩ := Upper.weaken hf he
  refine ⟨D+c,add_nonneg hD hc,?_⟩
  filter_upwards [h] with x hx
  rw [add_mul]
  linarith only [(abs_le.mp hx).2]

theorem Expansion.lower (hf : Expansion f c a e) (he : e < a) (hc : 0 < c) :
    Lower f a := by
  obtain ⟨D,_,h⟩ := hf
  have hp : 0 < c / 2 := half_pos hc
  refine ⟨c/2,hp,?_⟩
  filter_upwards [h, (tendsto_rpow_atTop (sub_pos.mpr he)).eventually
    (eventually_ge_atTop (D / (c / 2))), eventually_gt_atTop (0 : ℝ)] with x hx hu hx'
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hu)
    (rpow_nonneg hx'.le e)
  rw [mul_right_comm, ← rpow_add hx', sub_add_cancel] at hh
  linarith only [hh, (abs_le.mp hx).1]

theorem Lower.mono (h : Lower f a) (hfg : ∀ᶠ x : ℝ in atTop, f x ≤ g x) :
    Lower g a := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,(h.and hfg).mono fun _ hx => hx.1.trans hx.2⟩

theorem Expansion.approx {d : ℝ} (hf : Expansion f c a e)
    (hg : Upper (fun x => |g x - d * f x|) e) : Expansion g (d * c) a e := by
  apply (hg.add (Upper.mul hf (abs_nonneg d))).mono
  apply Eventually.of_forall
  intro x
  rw [← abs_mul, show g x - d * c * x ^ a = (g x - d * f x) + d * (f x - c * x ^ a) by ring]
  exact abs_add_le _ _

/-- The denominator is a separate hypothesis in the density question. -/
theorem density (hf : Upper f a) (hg : Lower g b)
    (hfg : ∀ᶠ x in atTop, 0 ≤ f x) (hab : a < b) :
    Upper (fun x => f x / g x) (-(b-a)) ∧
      Tendsto (fun x => f x / g x) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  have hu : ∀ᶠ x : ℝ in atTop, f x / g x ≤ C / D * x ^ (-(b-a)) := by
    filter_upwards [h,k,eventually_gt_atTop (0 : ℝ)] with x hx hy hp
    rw [neg_sub, rpow_sub hp, div_mul_div_comm]
    exact div_le_div₀ (by positivity) hx (by positivity) hy
  refine ⟨⟨C/D,by positivity,hu⟩,?_⟩
  have hl : ∀ᶠ x in atTop, 0 ≤ f x / g x := by
    filter_upwards [k,hfg,eventually_gt_atTop (0 : ℝ)] with x hx hy hp
    exact div_nonneg hy ((by positivity : 0 ≤ D * x ^ b).trans hx)
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).const_mul (C/D)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht hl hu

end BeyondBox.SpecializationFields
