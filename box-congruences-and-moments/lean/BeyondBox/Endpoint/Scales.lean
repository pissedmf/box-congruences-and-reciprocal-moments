module

public import BeyondBox.Endpoint.Cluster

/-!
# Radii at large rational denominators
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

def high : Filter ℚ := comap Rat.den atTop

theorem den : Tendsto Rat.den high atTop := tendsto_comap

theorem large : Tendsto (fun r : ℚ => (r.den:ℝ)) high atTop :=
  tendsto_natCast_atTop_atTop.comp den

theorem grows (ht : 0 < t) : Tendsto (fun r : ℚ => t*r.den/g r.den) high atTop := by
  have hk : 0 < Tail.cost (1/2) := exp_pos _
  have hh := ((tendsto_sqrt_atTop.comp large).const_mul_atTop ht).atTop_div_const hk
  refine tendsto_atTop_mono' high ?_ hh
  exact Eventually.of_forall fun r => by
    have hp := zero_lt_one.trans_le (gone r.den_pos)
    have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
    have he := (gle _).trans (Tail.pointwise r.den_pos (by norm_num : (0:ℝ)<1/2) (by norm_num))
    rw [show 1/2*log r.den=log (√(r.den:ℝ)) by rw [log_sqrt hd.le]; ring,exp_log
      (by positivity)] at he
    change t*√(r.den:ℝ)/Tail.cost (1/2) ≤ _
    rw [div_le_div_iff₀ hk hp]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t*√(r.den:ℝ))).trans_eq
      (by rw [mul_mul_mul_comm,mul_self_sqrt hd.le]; ring)

def chosen (t : ℝ) (r : ℚ) := ⌈t*r.den/g r.den⌉₊

theorem chosen_large (ht : 0 < t) : Tendsto (fun r => 3*chosen t r) high atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [(grows ht).eventually (eventually_ge_atTop (n:ℝ))] with r hr
  have hn : n ≤ chosen t r := Nat.cast_le (α:=ℝ) |>.mp (hr.trans (Nat.le_ceil _))
  omega

theorem at_scale (ht : 0 < t) (α s : ℝ) :
    ∀ᶠ r : ℚ in high, 4*((small r.den (1/t)).card:ℝ) ≤ g r.den →
      216*t^3 * severity α r ≤ s * g r.den^3 →
      t/48 ≤ statistic α s (3*chosen t r) := by
  filter_upwards [(grows ht).eventually (eventually_ge_atTop (1:ℝ))] with r he
  have hp := zero_lt_one.trans_le (gone r.den_pos)
  have hu := (Nat.ceil_lt_add_one (zero_le_one.trans he)).le
  have hm : 0 < chosen t r := Nat.ceil_pos.mpr (zero_lt_one.trans_le he)
  apply cluster ht hm
  · rw [mul_comm (g _)]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hh : (chosen t r:ℝ) ≤ 2*t*r.den/g r.den := by
    rw [mul_assoc, mul_div_assoc]
    unfold chosen
    linarith
  rw [mul_comm (g _)]
  exact (le_div_iff₀ hp).mp hh

end Endpoint

end BeyondBox.Pairs
