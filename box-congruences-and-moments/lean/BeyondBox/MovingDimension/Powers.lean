module

public import BeyondBox.MovingDimension.Base

/-!
# Choosing the exponent and normalizing the second moment
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real BeyondBox.Pairs.Spectrum BeyondBox.SelbergArc
open scoped Classical

namespace BeyondBox.MovingDimension

open scoped Topology ENNReal


variable {μ t θ ε d K C A n p : ℝ}

theorem gain_pos (hμ : 2 ≤ μ) (ht : t < 2/(μ-1)) : 0 < gain μ t := by
  rw [gain,sub_pos,lt_div_iff₀ (by linarith)]
  linarith [(lt_div_iff₀ (by linarith : 0 < μ-1)).mp ht]

theorem gain_le (hμ : 2 ≤ μ) (ht : 0 < t) : gain μ t ≤ 2-t := by
  have h : 2*(2+t)/μ ≤ 2+t := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  unfold gain
  linarith

theorem exponents (hμ : 2 ≤ μ) (ht : 0 < t) (hd : 0 < d) (hd' : d < gain μ t) :
    ∃ θ ε : ℝ, 0 < θ ∧ θ < 1/μ ∧ θ ≤ 1 ∧ 0 < ε ∧
      ε-2+t ≤ -d ∧ ε-4*θ+t*(2-2*θ) ≤ -d := by
  have h : (d+2*t)/(2*(2+t)) < 1/μ := by
    rw [div_lt_iff₀ (by positivity),one_div,inv_mul_eq_div]
    exact lt_sub_iff_add_lt.mp hd'
  obtain ⟨θ,hθ,hθ'⟩ := exists_between h
  have h₁ := hd'.trans_le (gain_le hμ ht)
  have h₂ := (div_lt_iff₀ (by positivity : 0 < 2*(2+t))).mp hθ
  let ε := min (2-t-d) (4*θ-t*(2-2*θ)-d)
  refine ⟨θ,ε,lt_trans (by positivity) hθ,hθ',hθ'.le.trans
    ((div_le_one (by linarith)).mpr (by linarith)),lt_min (by linarith) (by linarith),?_,?_⟩
  · linarith [show ε ≤ 2-t-d from min_le_left ..]
  linarith [show ε ≤ 4*θ-t*(2-2*θ)-d from min_le_right ..]

/-- A reciprocal-width bound implies that the minimum admissible scale
for the original variance estimate is eventually respected. -/
theorem scale_fits (ht : t < 2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K*(N:ℝ)^t ≤ (N:ℝ)^2 := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr ht)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop K),eventually_gt_atTop 0] with N hn hp
  change K ≤ (N:ℝ)^(2-t) at hn
  rw [rpow_sub (by positivity),rpow_two] at hn
  exact (le_div_iff₀ (by positivity)).mp hn

private theorem normalize (hn : 0 < n) (hp : 0 < p) (ha : 0 < A) (C θ ε : ℝ) :
    C*n^ε*(n^2*p + n^(4-4*θ)*p^(2*θ))/(A*n^2*p)^2 =
      C/A^2*(n^(ε-2)*p⁻¹ + n^(ε-4*θ)*(p⁻¹)^(2-2*θ)) := by
  rw [rpow_sub hn,rpow_sub hn,rpow_sub hn,inv_rpow hp.le,rpow_sub hp,
    rpow_two,rpow_two,show n^(4:ℝ) = n^4 by
      rw [show (4:ℝ) = ↑(4:ℕ) by norm_num, rpow_natCast]]
  field_simp

theorem relative_bound (hn : 1 ≤ n) (hp : 0 < p) (hk : 0 < K)
    (hc : 0 < C) (ha : 0 < A) (hw : p⁻¹ ≤ K*n^t) (hθ : θ ≤ 1)
    (he : ε-2+t ≤ -d) (he' : ε-4*θ+t*(2-2*θ) ≤ -d) :
    C*n^ε*(n^2*p + n^(4-4*θ)*p^(2*θ))/(A*n^2*p)^2 ≤
      (C/A^2*(K+K^(2-2*θ)))*n^(-d) := by
  have hn' := zero_lt_one.trans_le hn
  rw [normalize hn' hp ha,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hf : 0 ≤ 2-2*θ := by linarith
  apply add_le_add
  · calc
      _ ≤ n^(ε-2)*(K*n^t) := by gcongr
      _ = K*n^(ε-2+t) := by rw [rpow_add hn']; ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ n^(ε-4*θ)*(K*n^t)^(2-2*θ) := by gcongr
    _ = K^(2-2*θ)*n^(ε-4*θ+t*(2-2*θ)) := by
      rw [mul_rpow hk.le (by positivity),rpow_add hn',rpow_mul hn'.le t]
      ring
    _ ≤ _ := by gcongr

end BeyondBox.MovingDimension
