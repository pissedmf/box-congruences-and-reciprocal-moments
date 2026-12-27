module

public import BeyondBox.RankSlack.Integrals

/-!
# Dilation of the signed semialgebraic real region
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

open MeasureTheory Set
open scoped ENNReal Pointwise

def level (F : ℝ × ℝ → ℝ) (positive : Bool) (P B : ℝ) :=
  {z | (0 < |F z| ∧ |F z| ≤ B ∧ (positive = true → 0 < F z)) ∧ z ∈ squareBox P}

def realArea (F : ℝ × ℝ → ℝ) (positive : Bool) (P B : ℝ) :=
  volume.real (level F positive P B)

lemma area_le (F : ℝ × ℝ → ℝ) (positive : Bool) (P B : ℝ) (hp : 0 ≤ P) :
    |realArea F positive P B| ≤ 4*P^2 := by
  have hb : volume (squareBox P) ≠ ∞ := by rw [squareBox_measure hp]; exact ENNReal.ofReal_ne_top
  have hs : level F positive P B ⊆ squareBox P := fun _ hz => hz.2
  have h := measureReal_mono hs hb
  rw [measureReal_def (s := squareBox P),squareBox_measure hp,
    ENNReal.toReal_ofReal (by positivity)] at h
  rw [realArea,abs_of_nonneg measureReal_nonneg]
  exact h

variable {F : ℝ × ℝ → ℝ} {positive : Bool} {P T : ℝ} {n s : ℕ}

theorem level_scale (h : RegularForm F n) (hn : 0 < n) (ht : 0 < T) (hs : 0 < s) :
    level F positive P (T^n * (s:ℝ)^2) =
      radius T s n • (chosen F positive ∩ squareBox (P / radius T s n)) := by
  let u := radius T s n
  have hu := radius_pos ht hs n
  ext z
  obtain ⟨y,rfl⟩ : ∃ y : ℝ × ℝ, u • y = z :=
    ⟨u⁻¹ • z, smul_inv_smul₀ hu.ne' z⟩
  rw [show u = radius T s n from rfl,smul_mem_smul_set_iff₀ hu.ne']
  simp only [level,chosen,Set.mem_inter_iff,Set.mem_ofPred_eq,mem_squareBox,h.homogeneous,
    abs_mul,abs_of_pos (pow_pos hu n),← radius_degree hn,mul_pos_iff_of_pos_left (pow_pos hu n),
    mul_le_iff_le_one_right (pow_pos hu n),Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    abs_of_pos hu,le_div_iff₀ hu,mul_comm (radius T s n)]

theorem area_scale (h : RegularForm F n) (hn : 0 < n) (ht : 0 < T) (hs : 0 < s) :
    realArea F positive P (T^n * (s:ℝ)^2) =
      radius T s n ^ 2 * clip F positive (P / radius T s n) := by
  have hu := radius_pos ht hs n
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [realArea,measureReal_def,level_scale h hn ht hs,
    Measure.addHaar_smul_of_nonneg volume hu.le,hd,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _),clip,measureReal_def]

theorem scaled_area {β X δ : ℝ} (h : RegularForm F n) (hn : 6 ≤ n)
    (hβ : β * (n:ℝ) = 2) (hX : 0 < X) (hs : 0 < s) :
    realArea F positive (X ^ (β/2 + δ/4)) (X * (s:ℝ)^2) =
      X ^ β * scaled F positive n (X ^ δ) s := by
  let T := X ^ (β/2)
  have ht : 0 < T := by unfold T; positivity
  have he : T ^ n = X := by
    rw [show T = X ^ (β/2) from rfl,← Real.rpow_mul_natCast hX.le,
      show β/2 * n = 1 by linarith,Real.rpow_one]
  have ha := area_scale (positive := positive) (P := X ^ (β/2 + δ/4))
    h (by omega) ht hs
  rw [he] at ha
  have hu : X ^ (β/2 + δ/4) / radius T s n = (ratio n (X ^ δ) s)⁻¹ := by
    rw [radius,ratio,inv_div,← Real.rpow_mul hX.le,
      show δ * (1/4) = δ/4 by ring,Real.rpow_add hX]
    exact mul_div_mul_left _ _ ht.ne'
  have hv : radius T s n ^ 2 = X ^ β * (s:ℝ) ^ (4/(n:ℝ)) := by
    rw [radius,mul_pow,show T = X ^ (β/2) from rfl,
      ← Real.rpow_mul_natCast hX.le,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast
    rw [show β/2 * 2 = β by ring,show (2/(n:ℝ)) * 2 = 4/(n:ℝ) by ring]
  rw [ha,hu,hv,scaled]
  ring

end BeyondBox.RankSlack
