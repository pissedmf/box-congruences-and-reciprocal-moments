module

public import BeyondBox.HyperTransfer.Reduced
public import BeyondBox.Endpoint.Index

/-!
# Successive continued-fraction denominators at exponent two
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open Endpoint

variable {α : ℝ} {r t : ℚ}

/-- Use the adjacent determinant bound proved for the original box library. -/
theorem convergent_bound (h : CF.Link α r t) :
    |α*r.den-r.num| ≤ 1/(t.den:ℝ) := by
  have hr : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have ht : 0 < (t.den:ℝ) := by exact_mod_cast t.den_pos
  have he : severity α r = (r.den:ℝ)^2 * |α*r.den-r.num| := by
    rw [severity,Rat.cast_def,sub_div' hr.ne',abs_div,abs_of_pos hr]
    field_simp
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ (show 0 < (r.den:ℝ)^2 by positivity)
  rw [mul_one,← mul_assoc,← he]
  exact h.compare.1

theorem convergent_close (h : Irrational α) (n : ℕ) : Arc.close α (α.convergent n) := by
  have hi := CF.adjacent h n
  rw [Arc.close,← one_div]
  exact (convergent_bound hi).trans (one_div_le_one_div_of_le
    (by exact_mod_cast (α.convergent n).den_pos) (Nat.cast_le.mpr hi.grow))

theorem TypeTwo.convergent_growth (h : TypeTwo α) :
    Tendsto (fun n : ℕ => log (α.convergent (n+1)).den / log (α.convergent n).den)
      atTop (𝓝 1) := by
  have ht := Endpoint.den.comp (CF.tends h.irrational)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    ht.eventually (h.late (half_pos hε))] with n hn hh
  let r := α.convergent n
  let t := α.convergent (n+1)
  have hr : 1 < (r.den:ℝ) := by
    change 1 < r.den at hn
    exact_mod_cast hn
  have hp := zero_lt_one.trans hr
  have hlink := CF.adjacent h.irrational n
  have hle : (r.den:ℝ) ≤ t.den := Nat.cast_le.mpr hlink.grow
  have hq := hp.trans_le hle
  have hi : (r.den:ℝ)^(-(ε/2)) ≤ r.den*(1/(t.den:ℝ)) :=
    (hh r.num).trans (mul_le_mul_of_nonneg_left (convergent_bound hlink) hp.le)
  rw [rpow_neg hp.le,← one_div,mul_one_div,div_le_div_iff₀ (by positivity) hq,one_mul] at hi
  have hu := log_le_log hq hi
  rw [log_mul hp.ne' (by positivity),log_rpow hp] at hu
  change dist (log t.den/log r.den) 1 < ε
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (log_pos hr),div_lt_iff₀ (log_pos hr)]
  constructor <;> nlinarith only [hu,log_le_log hp hle,mul_pos hε (log_pos hr)]

/-- Synthesis 1432-1433, with Mathlib's actual real continued fractions. -/
theorem consecutive_exponent (hi : Irrational α) (he : reducedExponent α = (2:ℝ)) :
    Tendsto (fun n : ℕ => log (α.convergent (n+1)).den / log (α.convergent n).den)
      atTop (𝓝 1) :=
  (typeTwo_of_reduced hi he).convergent_growth

theorem first_cross (h : Irrational α) (X : ℝ) :
    ∃ i : ℕ, X ≤ (α.convergent (i+1)).den ∧
      (1 < X → ((α.convergent i).den:ℝ) < X) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (Endpoint.den.comp (CF.tends h))
  have hx : ∃ n : ℕ, X ≤ ((α.convergent (n+1)).den:ℝ) :=
    ((ht.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop X)).exists
  refine ⟨Nat.find hx,Nat.find_spec hx,fun hX => ?_⟩
  cases hm : Nat.find hx with
  | zero => rw [convergent_zero,Rat.den_intCast,Nat.cast_one]; exact hX
  | succ n => exact lt_of_not_ge (Nat.find_min hx (by omega : n < Nat.find hx))


end BeyondBox.HyperTransfer
