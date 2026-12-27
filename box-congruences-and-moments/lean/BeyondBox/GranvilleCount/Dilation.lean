module

public import BeyondBox.GranvilleCount.Area
public import BeyondBox.GranvilleCount.Scale

/-!
# The real binary factor at every trial square part
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ENNReal Pointwise

def binaryBody (F : ℝ × ℝ → ℝ) (n : ℕ) (T : ℝ) (m : ℕ) :=
  {z | 0 < |F z| ∧ |F z| ≤ T^(n:ℝ) * (m:ℝ)^2} ∩ squareBox (heightCap T)

def binaryVol (F : ℝ × ℝ → ℝ) (n : ℕ) (T : ℝ) (m : ℕ) :=
  volume.real (binaryBody F n T m)

variable {F : ℝ × ℝ → ℝ} {n m : ℕ} {T : ℝ}

theorem binaryVol_bounds (F : ℝ × ℝ → ℝ) (n : ℕ) (hT : 1 ≤ T) (m : ℕ) :
    0 ≤ binaryVol F n T m ∧ binaryVol F n T m ≤ 4 * (heightCap T)^2 := by
  have ht := zero_le_one.trans hT
  have hb := squareBox_measure (show 0 ≤ heightCap T by unfold heightCap; positivity)
  have hf := hb.trans_ne ENNReal.ofReal_ne_top
  refine ⟨measureReal_nonneg, (measureReal_mono (s₂ := squareBox (heightCap T))
    inter_subset_right hf).trans_eq ?_⟩
  rw [measureReal_def, hb, ENNReal.toReal_ofReal (by positivity)]

theorem RegularForm.dilation (h : RegularForm F n) (hn : 0 < n) (ht : 0 < T) (hm : 0 < m) :
    binaryBody F n T m = radius T m n • (body F ∩ squareBox (heightCap T / radius T m n)) := by
  let u := radius T m n
  have hu := radius_pos ht hm n
  ext z
  obtain ⟨y,rfl⟩ : ∃ y : ℝ × ℝ, u • y = z :=
    ⟨u⁻¹ • z, smul_inv_smul₀ hu.ne' z⟩
  rw [show u = radius T m n from rfl, smul_mem_smul_set_iff₀ hu.ne']
  simp only [binaryBody, body, mem_inter_iff, mem_ofPred_eq, mem_squareBox,
    h.homogeneous, abs_mul, abs_of_pos (pow_pos hu n), Real.rpow_natCast,
    ← radius_degree hn, mul_pos_iff_of_pos_left (pow_pos hu n),
    mul_le_iff_le_one_right (pow_pos hu n), Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, abs_of_pos hu, le_div_iff₀ hu, mul_comm (radius T m n)]

theorem RegularForm.scale (h : RegularForm F n) (hn : 0 < n) (ht : 0 < T) (hm : 0 < m) :
    binaryVol F n T m = radius T m n ^ 2 * area F (heightCap T / radius T m n) := by
  have hu := radius_pos ht hm n
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [binaryVol, measureReal_def, h.dilation hn ht hm,
    Measure.addHaar_smul_of_nonneg volume hu.le, hd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), area, measureReal_def]

theorem RegularForm.volume_estimate (h : RegularForm F n) (hn : 3 ≤ n) :
    0 < volume.real (body F) ∧
      VolumeEstimate 2 (exponent 2 n) (volume.real (body F)) (binaryVol F n) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n-2,by omega⟩
  have hd : 0 < d := by omega
  obtain ⟨C,hC,harea⟩ := h.area_tail hd
  refine ⟨h.positive hd, binary_volume (area := area F) hn hC (fun B hb ↦ (harea B hb).1)
    (fun B hb ↦ ?_) (fun T ht m hm ↦ h.scale (by omega) (zero_lt_one.trans_le ht) hm)⟩
  have hb' := zero_lt_one.trans_le hb
  exact (harea B hb').2.trans (div_le_div_of_nonneg_left hC.le hb' (le_self_pow₀ hb hd.ne'))

end BeyondBox.GranvilleCount
