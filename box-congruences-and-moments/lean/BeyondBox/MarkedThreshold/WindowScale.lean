module

public import BeyondBox.MarkedThreshold.Layout

/-!
# Passing from the outer logarithm to shifted dyadic windows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

private theorem rpow_scale {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ 2*y) (he : 0 ≤ e) (he' : e ≤ 1) : x^e ≤ 2*y^e := by
  refine (rpow_le_rpow hx h he).trans ?_
  rw [mul_rpow (by norm_num) hy]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he').trans_eq (rpow_one _)

structure WindowScale (L η T : ℝ) (d : ℕ) : Prop where
  large : 4 ≤ L
  hη : 0 < η
  hη' : η < 1/16
  ht : 256 ≤ T
  value : T = L^(η/16)
  exponent : 2 ≤ η/16 * d

variable {L η T : ℝ} {d : ℕ} (h : WindowScale L η T d)

namespace WindowScale

include h

theorem one : 1 ≤ L := by linarith [h.large]
theorem pos : 0 < T := by linarith [h.ht]

theorem wide : 1 + 2*L ≤ T^d := by
  have hl := h.large
  have hp : 0 < L := by linarith
  rw [h.value,← rpow_mul_natCast (by linarith [h.large] : 0 ≤ L)]
  have hv := rpow_le_rpow_of_exponent_le h.one h.exponent
  norm_num at hv
  nlinarith

theorem small : T^4 ≤ L^η := by
  have hl := h.large
  rw [h.value,← rpow_mul_natCast (by linarith [h.large] : 0 ≤ L)]
  exact rpow_le_rpow_of_exponent_le h.one (by push_cast; linarith [h.hη])

theorem ceiling : T ≤ L^(1/2-η/2) ∧ 2*L^(1/2-η/2) ≤ L/2 := by
  have hl : 0 < L := by linarith [h.large]
  have ht : T * L^(1/2-η/2) ≤ L := by
    rw [h.value,← rpow_add hl]
    exact (rpow_le_rpow_of_exponent_le h.one (by linarith [h.hη] :
      η / 16 + (1/2 - η/2) ≤ 1)).trans_eq (rpow_one _)
  refine ⟨?_,?_⟩
  · rw [h.value]
    exact rpow_le_rpow_of_exponent_le h.one (by linarith [h.hη'])
  · have he : 4 ≤ T := by linarith [h.ht]
    linarith [mul_le_mul_of_nonneg_right he (rpow_nonneg hl.le (1/2-η/2))]

theorem lower : T * L^(1/2-η) ≤ L^(1/2-η/2) := by
  rw [h.value,← rpow_add (by linarith [h.large] : 0 < L)]
  exact rpow_le_rpow_of_exponent_le h.one (by linarith [h.hη])

theorem cap : (divisions L : ℝ) ≤ 4 * d * log T := by
  have hl : 0 < L := by linarith [h.large]
  have hu : log L ≤ d * log T := by
    rw [← log_pow]
    exact log_le_log hl (by linarith [h.wide])
  have hg : 1 ≤ log L := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith [h.large] : (2:ℝ)^2 ≤ L)
    rw [log_pow] at hh
    push_cast at hh
    linarith [half_log_two]
  linarith [divisions_le h.one]

theorem window {y : ℝ} (hl : L/2 ≤ y) (hu : y ≤ 2*L) :
    T ≤ y ∧ y ≤ T^d ∧ 16*T ≤ y^(η/4) ∧ T ≤ y^(1-η/4) ∧
    y^(1/2-η/2) ≤ L/2 ∧ L^(1/2-η) ≤ y^(1/2-η/2) := by
  have ht := h.ht
  have he := h.hη
  have he' := h.hη'
  have hv : 1 ≤ y := by linarith [h.large]
  have hp : 0 ≤ L := by linarith [h.large]
  have hy : 0 ≤ y := by linarith
  have hi : L ≤ 2*y := by linarith
  have h1 := rpow_scale hp hy hi (by linarith : 0 ≤ η/4) (by linarith)
  have h2 := rpow_scale hp hy hi (by linarith : 0 ≤ 1/2-η/2) (by linarith)
  have ht4 : T^4 = L^(η/4) := by
    rw [h.value,← rpow_mul_natCast hp,show η/16 * (4:ℕ) = η/4 by push_cast; ring]
  have hlower : 16*T ≤ y^(η/4) := by
    have hc : 32 ≤ T^3 := (by norm_num : (32:ℝ) ≤ 256^3).trans
      (pow_le_pow_left₀ (by norm_num) ht 3)
    linarith [mul_le_mul_of_nonneg_right hc h.pos.le]
  obtain ⟨h3,h4⟩ := h.ceiling
  refine ⟨by linarith,by linarith [h.wide],hlower,?_,?_,?_⟩
  · exact (show T ≤ y^(η/4) by linarith).trans
      (rpow_le_rpow_of_exponent_le hv (by linarith))
  · exact (rpow_scale hy hp hu (by linarith) (by linarith)).trans h4
  · linarith [mul_le_mul_of_nonneg_right (show 2 ≤ T by linarith)
      (rpow_nonneg hp (1/2-η)),h.lower]

end WindowScale

end BeyondBox.MarkedThreshold
