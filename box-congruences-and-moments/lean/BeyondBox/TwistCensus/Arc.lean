module

public import BeyondBox.TwistCensus.Spacing

/-!
# Annular packing near the real branch directions
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames BeyondBox.TwistAsymptotic.Cusp
open scoped Classical

namespace BeyondBox.TwistCensus

def unit (v : Vec) := (H v)⁻¹ • realPair v

variable {A B : ℤ} {v w : Vec} {m Y U : ℝ}

lemma unit_norm (h : regular v) : ‖unit v‖ = 1 := by
  rw [unit, norm_smul, Real.norm_eq_abs, height_norm,
    abs_of_pos (inv_pos.mpr (H_pos h)), inv_mul_cancel₀ (H_pos h).ne']

lemma unit_gap (hv : regular v) (hw : regular w) (he : axis v = axis w) :
    |ratio v - ratio w| = |(unit v).1 * (unit w).2 - (unit w).1 * (unit v).2| := by
  have he' : (unit v).1 * (unit w).2 - (unit w).1 * (unit v).2 =
      (cross v w : ℝ) / (H v * H w) := by
    simp [unit, realPair, cross, div_eq_mul_inv]
    ring
  rw [he', abs_div, det_ratio hv hw he, abs_of_pos (mul_pos (H_pos hv) (H_pos hw)),
    mul_div_cancel_right₀ _ (mul_pos (H_pos hv) (H_pos hw)).ne']

lemma lin_gap {z w : ℝ × ℝ} {r : Option ℝ} {δ : ℝ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hx : |lin r z| ≤ δ) (hy : |lin r w| ≤ δ) :
    |z.1*w.2 - w.1*z.2| ≤ 2*δ := by
  have hz' : |z.1| ≤ 1 ∧ |z.2| ≤ 1 := by simpa [Prod.norm_def] using hz.le
  have hw' : |w.1| ≤ 1 ∧ |w.2| ≤ 1 := by simpa [Prod.norm_def] using hw.le
  rw [two_mul]
  cases r with
  | none =>
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hz'.1).trans hy
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw'.1).trans hx
  | some a =>
    rw [show z.1*w.2 - w.1*z.2 = lin (some a) z*w.2 - lin (some a) w*z.2 by simp [lin]; ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw'.2).trans hx
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hz'.2).trans hy

/-- A finite cover of the unit circle in the sup norm. -/
structure Fan (A B : ℤ) where
  charts : Finset (Option ℝ × ℝ)
  pos : ∀ b ∈ charts, 0 < b.2
  cover : ∀ z : ℝ × ℝ, ‖z‖ = 1 → ∃ b ∈ charts, |lin b.1 z| ≤ b.2 * |realQ A B z|

theorem fan_exists (hd : 4*A^3+27*B^2 ≠ 0) : Nonempty (Fan A B) := by
  obtain ⟨F,hF,he⟩ := Cusp.cover hd
  exact ⟨⟨F,hF,he⟩⟩

namespace Fan

variable (F : Fan A B)

def cost := ∑ b ∈ F.charts, (4 + 64*b.2)

lemma arc_cost {c : ℝ} (hc : 0 < c) (hy : 0 < Y) (hm : 0 < m) :
    4 * (1 + 2 * (2 * (c * (U^4 / Y^4))) * (2*Y)^2 / m^2) ≤
      (4 + 64*c) * (1 + U^4 / (m^2*Y^2)) := by
  have he : 4 * (1 + 2 * (2 * (c * (U^4 / Y^4))) * (2*Y)^2 / m^2) =
      4 + 64*c * (U^4 / (m^2*Y^2)) := by
    field_simp
    ring
  rw [he]
  linarith [show 0 ≤ U^4 / (m^2*Y^2) by positivity]

lemma unit_small (hy : 0 < Y) (hv : Y ≤ H v) (hq : |(Q A B v : ℝ)| ≤ U^4) :
    |realQ A B (unit v)| ≤ U^4 / Y^4 := by
  have hp := hy.trans_le hv
  rw [unit, realQ_scale, ← value_cast, abs_mul,
    abs_of_nonneg (show 0 ≤ (H v)⁻¹^4 by positivity), inv_pow,
    ← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right hq (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hy.le hv _))

theorem arcs (S : Finset Vec) (hy : 0 < Y) (hm : 0 < m)
    (hv : ∀ v ∈ S, regular v ∧ Y ≤ H v ∧ H v ≤ 2*Y ∧ |(Q A B v : ℝ)| ≤ U^4)
    (hg : ∀ v ∈ S, ∀ w ∈ S, cross v w ≠ 0 → m^2 ≤ |(cross v w : ℝ)|) :
    (S.card : ℝ) ≤ F.cost * (1 + U^4 / (m^2*Y^2)) := by
  let R (b : Option ℝ × ℝ) := S.filter fun v =>
    |lin b.1 (unit v)| ≤ b.2 * (U^4 / Y^4)
  have hs : S ⊆ F.charts.biUnion R := by
    intro v h
    obtain ⟨hr, hh, _, hq⟩ := hv v h
    obtain ⟨b, hb, he⟩ := F.cover _ (unit_norm hr)
    exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨h,
      he.trans (mul_le_mul_of_nonneg_left (unit_small hy hh hq) (F.pos b hb).le)⟩⟩
  have hcard : (S.card : ℝ) ≤ ∑ b ∈ F.charts, ((R b).card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  rw [cost, sum_mul]
  refine hcard.trans (sum_le_sum fun b hb => ?_)
  have hc := F.pos b hb
  refine le_trans ?_ (arc_cost hc hy hm)
  refine chart_count hm (by positivity) (by positivity) ?_ ?_ ?_
  · intro v h
    have hu := hv v (mem_filter.mp h).1
    exact ⟨hu.1, hu.2.2.1⟩
  · exact fun v h w h' => hg v (mem_filter.mp h).1 w (mem_filter.mp h').1
  · intro v h w h' he
    have hr := (hv v (mem_filter.mp h).1).1
    have hr' := (hv w (mem_filter.mp h').1).1
    rw [unit_gap hr hr' he]
    exact lin_gap (unit_norm hr) (unit_norm hr') (mem_filter.mp h).2 (mem_filter.mp h').2

end Fan

end BeyondBox.TwistCensus
