module

public import BeyondBox.Drift.Limit

/-!
# Stability of the cubic criterion under integer multiplication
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

theorem smaller (hd : 0 < d) (r : ℚ) :
    r.den ∣ (r/d).den ∧ (r/d).den ≤ r.den*d := by
  have hh := Rat.mul_den_dvd (r/d) d
  have he := (Arc.denominators (r/d) hd).2
  rw [Rat.den_natCast,mul_one,div_mul_cancel₀ _ (by positivity)] at hh
  rw [div_mul_cancel₀ _ (by positivity)] at he
  exact ⟨hh,he⟩

theorem shrinks (hd : 0 < d) :
    Tendsto (fun r : ℚ => r/d) high high := by
  refine tendsto_comap_iff.mpr (tendsto_atTop_mono ?_ den)
  intro r
  exact Nat.le_of_dvd (r/d).den_pos (smaller hd r).1

theorem divide (hd : 0 < d) (α : ℝ) (r : ℚ) :
    severity α (r/d) ≤ (d:ℝ)^2 * severity (α*d) r := by
  have he : ((r/d).den:ℝ) ≤ r.den*(d:ℝ) := by exact_mod_cast (smaller hd r).2
  unfold severity
  rw [Rat.cast_div,Rat.cast_natCast,sub_div' (by positivity : (d:ℝ) ≠ 0),abs_div,
    abs_of_pos (by positivity : (0:ℝ) < d)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 3)
    (by positivity)).trans_eq ?_
  field_simp

theorem Regular.times (h : Regular α) (hd : 0 < d) : Regular (α*d) := by
  intro K hk
  have hp : 0 < (d:ℝ)^2*K := by positivity
  filter_upwards [(shrinks hd).eventually (h _ hp)] with r hr
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gnn _)
    (gmono (r/d).den_pos (smaller hd r).1) 3) hp.le
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (d:ℝ))
  rw [← mul_assoc]
  exact he.trans_lt (hr.trans_le (divide hd _ _))

end Endpoint

end BeyondBox.Pairs
