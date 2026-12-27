module

public import BeyondBox.SquareAlgebra.Height
public import BeyondBox.SquareAlgebra.Box

/-!
# Lower projective height from a branch-value bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Filter Real Topology

private theorem small_branch :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d u v : ℝ, |d| < δ → |u| < δ → |v| < δ → -R d u v < 7000 := by
  let f (x : ℝ × ℝ × ℝ) := -R x.1 x.2.1 x.2.2
  have h : ContinuousAt f (0,0,0) := by
    unfold f R
    fun_prop
  have h₀ : f (0,0,0) < 7000 := by norm_num [f,R]
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (h.tendsto.eventually (eventually_lt_nhds h₀))
  refine ⟨δ,hδ,fun d u v hd hu hv => h (y := (d,u,v)) ?_⟩
  simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hd (And.intro hu hv)

theorem lower_coordinate_height :
    ∃ B : ℝ, ∀ H : ℝ, 0 < H → ∀ x : Triple,
      7000 * H^9 ≤ ((-R x.1 x.2.1 x.2.2 : ℤ) : ℝ) →
      log H - B ≤ log (coordinateSize x)/3 := by
  obtain ⟨δ,hδ,h⟩ := small_branch
  let c := min (δ^3) δ
  have hc : 0 < c := lt_min (pow_pos hδ _) hδ
  refine ⟨-log c / 3, fun H hH x hx => ?_⟩
  have hsize : c * H^3 ≤ coordinateSize x := by
    by_contra! hlt
    have hdu : (max |(x.1:ℝ)| |(x.2.1:ℝ)|)^3 < c * H^3 := (le_max_left _ _).trans_lt hlt
    have hdu' : max |(x.1:ℝ)| |(x.2.1:ℝ)| < δ * H := by
      by_contra! hge
      have ht := pow_le_pow_left₀ (mul_pos hδ hH).le hge 3
      rw [mul_pow] at ht
      exact not_lt.mpr ((mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hH 3).le).trans ht) hdu
    obtain ⟨hd,hu⟩ := max_lt_iff.mp hdu'
    have hv : |(x.2.2:ℝ)| < δ * H^3 :=
      ((le_max_right _ _).trans_lt hlt).trans_le
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_pos hH 3).le)
    have h' := h ((x.1:ℝ)/H) ((x.2.1:ℝ)/H) ((x.2.2:ℝ)/H^3)
      (by rw [abs_div, abs_of_pos hH]; exact (div_lt_iff₀ hH).mpr hd)
      (by rw [abs_div, abs_of_pos hH]; exact (div_lt_iff₀ hH).mpr hu)
      (by rw [abs_div, abs_of_pos (pow_pos hH 3)]; exact (div_lt_iff₀ (pow_pos hH _)).mpr hv)
    rw [Int.cast_neg, R_scale hH.ne'] at hx
    linarith only [hx, mul_lt_mul_of_pos_left h' (pow_pos hH 9)]
  have hlog := log_le_log (mul_pos hc (pow_pos hH _)) hsize
  rw [log_mul hc.ne' (pow_ne_zero _ hH.ne'), log_pow] at hlog
  push_cast at hlog
  linarith

end BeyondBox.SquareAlgebra
