module

public import BeyondBox.TwistPlanar.Average

/-!
# Quartic dilation and the raw index estimate
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory BeyondBox.TwistFrames BeyondBox.TwistAsymptotic BeyondBox.TwistDirections
open scoped Classical

namespace BeyondBox.TwistPlanar

open scoped Pointwise

theorem win_scale (A B : ℤ) (η U : ℝ) {c : ℝ} (hc : 0 < c) (p : Plane) :
    c • p ∈ win A B η U ↔ p ∈ win A B η (U / c) := by
  have h : 0 < c^4 := pow_pos hc _
  simp only [win, Set.mem_ofPred_eq, realQ_scale, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, abs_mul, abs_of_pos hc, div_pow, ← mul_div_assoc,
    div_lt_iff₀ h, le_div_iff₀ h, div_right_comm U c η, le_div_iff₀ hc]
  rw [mul_comm (c^4), mul_comm c, mul_comm c]

private theorem win_one (A B : ℤ) {η : ℝ} (hη : 0 < η) :
    win A B η 1 = realWindow (realQ A B) η := by
  ext p
  simp only [win, realWindow, Set.mem_ofPred_eq, Set.mem_Ioc, one_pow, mul_one,
    Prod.norm_def, Real.norm_eq_abs, ← max_le_iff]
  rw [le_div_iff₀ hη, mul_comm _ η]

private theorem win_eq (A B : ℤ) {η U : ℝ} (hη : 0 < η) (hU : 0 < U) :
    win A B η U = U • realWindow (realQ A B) η := by
  have h (p) : U • p ∈ win A B η U ↔ p ∈ realWindow (realQ A B) η := by
    rw [win_scale A B _ _ hU, div_self hU.ne', win_one A B hη]
  ext p
  rw [Set.mem_smul_set]
  refine ⟨fun hp => ⟨U⁻¹ • p,(h _).mp ?_,smul_inv_smul₀ hU.ne' _⟩,?_⟩
  · rwa [smul_inv_smul₀ hU.ne']
  rintro ⟨x,hx,rfl⟩
  exact (h _).mpr hx

theorem win_volume (A B : ℤ) {η U : ℝ} (hη : 0 < η) (hU : 0 < U) :
    volume.real (win A B η U) = U^2 * volume.real (realWindow (realQ A B) η) := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [win_eq A B hη hU, measureReal_def, Measure.addHaar_smul_of_nonneg volume hU.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [Module.finrank_prod, measureReal_def]

def points (A B : ℤ) (η U : ℝ) (d g r : ℕ) : Finset Vec :=
  (pool d g r (U/η)).filter fun v => emb v ∈ win A B η U

theorem points_mem {A B : ℤ} {η U : ℝ} {d g r : ℕ} (hd : 0 < d) (hg : 0 < g) {v : Vec} :
    v ∈ points A B η U d g r ↔ lat d g r v ∧ emb v ∈ win A B η U := by
  rw [points, mem_filter]
  refine ⟨fun h => ⟨pool_lat h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  exact mem_pool h.1 (tile_zero hd hg)
    (by simpa only [emb, Prod.fst_zero, add_zero] using h.2.2.1)
    (by simpa only [emb, Prod.snd_zero, add_zero] using h.2.2.2)

theorem emb_Q (A B : ℤ) (v : Vec) : realQ A B (emb v) = (Q A B v:ℝ) := by
  simp [realQ, realG, emb, Q, G]

/-- Uniform count before imposing content one. -/
theorem raw_discrepancy (A B : ℤ) {η U : ℝ} (hη : 0 < η) (hU : 0 < U)
    {d g : ℕ} (hd : 0 < d) (hg : 0 < g) (r : ℕ) :
    |((points A B η U d g r).card:ℝ) -
      U^2 * volume.real (realWindow (realQ A B) η) / ((d:ℝ)*g)| ≤
      20 * (1 + 2 * (U/η)) := by
  simpa only [count, add_zero, points, win_volume A B hη hU] using
    discrepancy A B hη hU hd hg r

end BeyondBox.TwistPlanar
