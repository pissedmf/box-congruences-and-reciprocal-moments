module

public import BeyondBox.PellGaps.Approx
public import BeyondBox.PellGaps.Circle
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Field

/-!
# The exact nearest-integer error for the unbalanced Pell indices
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Filter
open scoped Topology

theorem near_of_small {x : ℝ} {p : ℤ} (hp : |x-p| < 1/2) : near x = |x-p| := by
  have ht : round x = p := by
    rw [round_eq_iff, Set.mem_Ico]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
    constructor <;> linarith
  rw [near,ht]

namespace Quad
variable (Q : Quad) {P : Orbit}

theorem nearest_norm {q : ℤ} (hq : 0 < q) :
    (Q.m : ℝ) ≤ near (Q.α * q) * (Q.S * q + Q.A * near (Q.α * q)) := by
  have h := Q.norm_min (p := round (Q.α * q)) (Or.inr hq.ne') (Or.inl rfl)
  rw [abs_of_pos (Int.cast_pos.mpr hq)] at h
  exact h

def upperIndex (P : Orbit) (k : ℕ) := Q.A * P.X k + P.Y k

theorem index_comparison (P : Orbit) (k : ℕ) :
    P.E ^ k ≤ 2 * (Q.upperIndex P k : ℝ) ∧
    (Q.upperIndex P k : ℝ) ≤ ((Q.A : ℝ) + 1) * P.E ^ k := by
  have hax : P.X k ≤ Q.A * P.X k :=
    le_mul_of_one_le_left (P.X_pos _).le Q.pos
  have hl : P.X k ≤ Q.upperIndex P k := hax.trans (le_add_of_nonneg_right (P.Y_nonneg k))
  have hxy : (P.Y k : ℝ) < P.X k := by exact_mod_cast P.Y_lt_X k
  refine ⟨(P.power_le_X k).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) two_pos.le
  · rw [upperIndex, Int.cast_add, Int.cast_mul]
    have ha := Q.A_pos
    linarith [mul_le_mul_of_nonneg_left (P.X_le_power k)
      (by positivity : 0 ≤ (Q.A : ℝ) + 1)]

theorem bounded_ratio (P : Orbit) (k : ℕ) :
    (Q.upperIndex P (k+1) : ℝ) ≤ 2 * ((Q.A : ℝ) + 1) * P.E * Q.upperIndex P k := by
  refine (Q.index_comparison P (k+1)).2.trans ?_
  rw [pow_succ]
  have ha := Q.A_pos
  have he := P.E_pos
  linarith [mul_le_mul_of_nonneg_left (Q.index_comparison P k).1
    (by positivity : 0 ≤ ((Q.A : ℝ) + 1)*P.E)]

def pellQ (P : Orbit) (k : ℕ) : ℤ := 4 * Q.A * P.X k * P.Y k

theorem pellQ_difference (P : Orbit) (k : ℕ) :
    Q.pellQ P k = (Q.A * P.X k + P.Y k)^2 - (Q.A * P.X k - P.Y k)^2 := by
  unfold pellQ
  ring

theorem pell_distance (hd : P.d = Q.D) {k : ℕ} (hk : 0 < k) :
    near (Q.α * Q.pellQ P k) = (P.E ^ (2*k))⁻¹ := by
  obtain ⟨p,hp⟩ := Q.double_error hd k
  have ht : |Q.α * Q.pellQ P k - p| < 1/2 := by
    rw [pellQ, hp, one_div]
    exact inv_lt_inv₀ (pow_pos P.E_pos _) two_pos |>.mpr
      (P.two_lt_E.trans_le (le_self_pow₀ P.one_lt_E.le (by omega : 2*k ≠ 0)))
  exact (near_of_small ht).trans hp

theorem pell_product (hd : P.d = Q.D) {k : ℕ} (hk : 0 < k) :
    (Q.pellQ P k : ℝ) * near (Q.α * Q.pellQ P k) =
      (Q.A : ℝ) / Q.S * (1 - ((P.E ^ (2*k))⁻¹)^2) := by
  rw [Q.pell_distance hd hk, Q.S_orbit hd, pellQ]
  push_cast
  have hs := P.s_pos
  have he := (pow_pos P.E_pos (2*k)).ne'
  rw [div_mul_eq_mul_div, eq_div_iff hs.ne']
  have h₁ := congrArg (fun x : ℝ ↦ x*(P.E^(2*k))⁻¹) (P.product k)
  simp only [sub_mul, mul_inv_cancel₀ he] at h₁
  linear_combination (Q.A : ℝ) * h₁

theorem pell_product_limit (hd : P.d = Q.D) :
    Tendsto (fun k : ℕ ↦ (Q.pellQ P k : ℝ) * near (Q.α * Q.pellQ P k))
      atTop (𝓝 ((Q.A : ℝ) / Q.S)) := by
  have ht : Tendsto (fun k : ℕ ↦ 2*k) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k ↦ by simp only [id_eq]; omega) tendsto_id
  have hi : Tendsto (fun k : ℕ ↦ (P.E ^ (2*k))⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt P.one_lt_E).comp ht).inv_tendsto_atTop
  have hx := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hi.pow 2)).const_mul ((Q.A : ℝ) / Q.S)
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one] at hx
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (Q.pell_product hd hk).symm

end Quad
end BeyondBox.PellGaps
