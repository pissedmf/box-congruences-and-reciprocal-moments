module

public import BeyondBox.TwistMinimum.Average
public import BeyondBox.TwistMinimum.Reduction

/-!
# Transport of the reduced count to the original lattice
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory BeyondBox.TwistFrames BeyondBox.TwistDirections BeyondBox.TwistAsymptotic BeyondBox.TwistPlanar
open scoped Classical

namespace BeyondBox.TwistMinimum

variable {d g r : ℕ} {v w : Vec}

private theorem inverse_coord {D L Y p a b x y R : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hY : 0 ≤ Y) (ha : |a| ≤ Y) (hb : |b| ≤ Y) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hR : L * R ≤ 2 * D) (he : p * D = a*y - b*x) :
    |p| ≤ 4 * Y / L := by
  have h : |p| * D ≤ 2 * Y * R := by
    rw [← abs_of_pos hD, ← abs_mul, he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul ha hy (abs_nonneg _) hY, mul_le_mul hb hx (abs_nonneg _) hY]
  rw [le_div_iff₀ hL]
  exact (mul_le_mul_iff_left₀ hD).mp (by
    linarith [mul_le_mul_of_nonneg_left hR hY, mul_le_mul_of_nonneg_left h hL.le])

private theorem support_bound (A B : ℤ) {η U L : ℝ} (hη : 0 < η) (hU : 0 < U)
    (hL : 0 < L) (hv : L ≤ H v) (hw : H v ≤ H w)
    (hd : 0 < d) (hg : 0 < g) (hdet : cross v w = (d:ℤ)*g)
    (hb : H v * H w ≤ 2 * ((d:ℝ)*g)) :
    supported (patch A B η U v w) (4 * (U/η) / L) := by
  intro p hp
  have hh : chart v w p ∈ win A B η U := hp
  have hD : 0 < (d:ℝ)*g := by positivity
  have hy := div_nonneg hU.le hη.le
  have hv' := max_le_iff.mp hw
  have hw' := max_le_iff.mp (le_refl (H w))
  have hR : L * H w ≤ 2 * ((d:ℝ)*g) :=
    (mul_le_mul_of_nonneg_right hv (hL.le.trans (hv.trans hw))).trans hb
  have he : (v.1:ℝ)*w.2 - w.1*v.2 = (d:ℝ)*g := by
    unfold cross at hdet
    exact_mod_cast hdet
  constructor
  · apply inverse_coord hD hL hy hh.2.1 hh.2.2 hw'.1 hw'.2 hR
    rw [chart_apply, ← he]
    ring
  apply inverse_coord hD hL hy hh.2.2 hh.2.1 hv'.2 hv'.1 hR
  rw [chart_apply, ← he]
  ring

private theorem area (A B : ℤ) {η U : ℝ} (hη : 0 < η) (hU : 0 < U)
    (hd : 0 < d) (hg : 0 < g) (hdet : cross v w = (d:ℤ)*g) :
    volume.real (patch A B η U v w) =
      U^2 * volume.real (realWindow (realQ A B) η) / ((d:ℝ)*g) := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have he : LinearMap.det (chart v w) = (d:ℝ)*g := by
    rw [chart_det, hdet, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  have hn : LinearMap.det (chart v w) ≠ 0 := by rw [he]; positivity
  rw [← win_volume A B hη hU, patch, measureReal_def,
    Measure.addHaar_preimage_linearMap volume hn, he, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), mul_comm, ← div_eq_mul_inv]
  rfl

private theorem grid_mem {p : Vec} {Y : ℝ} (hx : |(p.1:ℝ)| ≤ Y) (hy : |(p.2:ℝ)| ≤ Y) :
    p ∈ grid Y := by
  have h : lat 1 1 0 p := by simp [lat]
  exact mem_pool h (tile_zero Nat.zero_lt_one Nat.zero_lt_one)
    (by simpa only [Prod.fst_zero,add_zero] using hx)
    (by simpa only [Prod.snd_zero,add_zero] using hy)

private theorem cardinal (A B : ℤ) (η U : ℝ) (hd : 0 < d) (hg : 0 < g)
    (hv : lat d g r v) (hw : lat d g r w) (hdet : cross v w = (d:ℤ)*g)
    {Y : ℝ} (hs : supported (patch A B η U v w) Y) :
    TwistPlanar.count (grid Y) (patch A B η U v w) 0 =
      ((points A B η U d g r).card:ℝ) := by
  have hinj := mix_inj (show cross v w ≠ 0 by rw [hdet]; positivity)
  have hc (z) : chart v w (emb z) = emb (mix v w z) := by
    simp [chart_apply,emb,mix]
  unfold TwistPlanar.count
  rw [← card_image_of_injective _ hinj]
  congr 2
  ext p
  rw [mem_image, points_mem hd hg]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hz' := (mem_filter.mp hz).2
    rw [add_zero, patch, Set.mem_preimage, hc] at hz'
    exact ⟨mix_lat hv hw _,hz'⟩
  rintro ⟨hp,hh⟩
  obtain ⟨z,rfl⟩ := mix_surj hd hg hv hw hdet hp
  have hz : emb z ∈ patch A B η U v w := by rwa [patch, Set.mem_preimage, hc]
  have hb := hs _ hz
  exact ⟨z, mem_filter.mpr ⟨grid_mem hb.1 hb.2, by rwa [add_zero]⟩,rfl⟩

/-- Any lower bound on the sup-norm minimum can be used in the discrepancy. -/
theorem raw (A B : ℤ) {η U L : ℝ} (hη : 0 < η) (hU : 0 < U) (hL : 0 < L)
    (hd : 0 < d) (hg : 0 < g) (r : ℕ)
    (hmin : ∀ v, lat d g r v → v ≠ 0 → L ≤ H v) :
    |((points A B η U d g r).card:ℝ) -
      U^2 * volume.real (realWindow (realQ A B) η) / ((d:ℝ)*g)| ≤
      24 * (1 + 2 * (4 * (U/η) / L)) := by
  obtain ⟨v,w,hv,hw,he,hn,hord,hb⟩ := short_basis hd hg r
  have hs := support_bound A B hη hU hL (hmin v hv hn) hord hd hg he hb
  have h := grid_discrepancy A B η U v w (by positivity) hs
  rwa [area A B hη hU hd hg he, cardinal A B η U hd hg hv hw he hs] at h

end BeyondBox.TwistMinimum
