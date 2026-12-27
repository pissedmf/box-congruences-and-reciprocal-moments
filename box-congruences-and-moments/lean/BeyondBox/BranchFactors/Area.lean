module

public import BeyondBox.BranchFactors.Shell
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Real volume and the decay of the contribution beyond the height box
-/

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Set
open scoped Classical

namespace BeyondBox.BranchFactors

open scoped ENNReal
variable {B a : ℕ} {f : ℝ × ℝ → ℝ}

def outside (f : ℝ × ℝ → ℝ) (L : ℝ) := {x | x ∈ region f ∧ L ≤ height x}

theorem shells_cover {L : ℝ} (hl : 0 < L) :
    outside f L ⊆ ⋃ n : ℕ, shell f (2^n*L) := by
  rintro x ⟨hx,h⟩
  obtain ⟨n,hn,hp⟩ := exists_nat_pow_near ((one_le_div hl).mpr h) (by norm_num : (1:ℝ) < 2)
  refine mem_iUnion.mpr ⟨n,hx,(le_div_iff₀ hl).mp hn,?_⟩
  have h' := (div_lt_iff₀ hl).mp hp
  rw [pow_succ',mul_assoc] at h'
  exact h'.le

theorem volume_decay {K e : ℝ} (hk : 0 ≤ K) (he : e < 0)
    (h : ∀ R : ℝ, 0 < R → volume (shell f R) ≤ ENNReal.ofReal (K * R^e)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      volume (outside f L) ≤ ENNReal.ofReal (C * L^e) := by
  have hg := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) he
  have hp := sub_pos.mpr hg
  refine ⟨K * (1 - 2^e)⁻¹,by positivity,?_⟩
  intro L hl
  have hs := (summable_geometric_of_lt_one (by positivity) hg).mul_left (K * L^e)
  refine ((measure_mono (shells_cover hl)).trans (measure_iUnion_le _)).trans ?_
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (K * L^e * ((2:ℝ)^e)^n) := by
      apply tsum_le_tsum
      intro n
      refine (h _ (by positivity)).trans_eq ?_
      rw [mul_rpow (by positivity) hl.le,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm (n:ℝ) e,rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      ring_nf
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs,tsum_mul_left,
        tsum_geometric_of_lt_one (by positivity) hg]
      ring_nf

theorem region_pos (hf : Homogeneous f B) (hb : 0 < B)
    (hc : Continuous f) (hn : ∃ z, f z ≠ 0) :
    0 < volume (region f) := by
  obtain ⟨⟨x,y⟩,hx⟩ := hn
  let r := (1 + |f (x,y)|)⁻¹
  have hz := abs_pos.mpr hx
  have hr : 0 < r := by unfold r; positivity
  have hs : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have ht : r ^ B * |f (x,y)| < 1 := by
    have hu : r ^ B ≤ r := by
      simpa using pow_le_pow_of_le_one hr.le hs.le (show 1 ≤ B from hb)
    refine (mul_le_mul_of_nonneg_right hu hz.le).trans_lt ?_
    exact (inv_mul_lt_iff₀ (by positivity : 0 < 1 + |f (x,y)|)).mpr (by linarith)
  let U := {z | 0 < |f z| ∧ |f z| < 1}
  have hu : IsOpen U := (isOpen_lt continuous_const hc.abs).inter
    (isOpen_lt hc.abs continuous_const)
  have hv : (r*x,r*y) ∈ U := by
    change 0 < |f (r*x,r*y)| ∧ |f (r*x,r*y)| < 1
    rw [hf,abs_mul,abs_pow,abs_of_pos hr]
    exact ⟨mul_pos (pow_pos hr _) hz,ht⟩
  exact (hu.measure_pos volume ⟨_,hv⟩).trans_le
    (measure_mono (fun _ h => ⟨h.1,h.2.le⟩ : U ⊆ region f))

theorem region_finite {C e : ℝ}
    (h : volume (outside f 1) ≤ ENNReal.ofReal (C * (1:ℝ)^e)) :
    volume (region f) < ∞ := by
  have hsub : region f ⊆ strip 1 1 0 ∪ outside f 1 := by
    intro z hz
    rcases le_total 1 (height z) with h|h
    · exact Or.inr ⟨hz,h⟩
    · obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
      exact Or.inl ⟨abs_le.mp h₁,by simpa using h₂⟩
  refine (((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add le_rfl h)).trans_lt ?_
  rw [strip_volume zero_le_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩

theorem real_factor (ha : 0 < a) (hb : 2*a < B) (hf : Homogeneous f B)
    (hc : Continuous f) (hn : ∃ z, f z ≠ 0)
    (h₁ : OrderBound (fun t => f (1,t)) a) (h₂ : OrderBound (fun t => f (t,1)) a) :
    0 < volume (region f) ∧ volume (region f) < ∞ ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      volume (outside f L) ≤ ENNReal.ofReal (C * L ^ (2-(B:ℝ)/a)) := by
  have he : 2-(B:ℝ)/a < 0 := sub_neg.mpr
    ((lt_div_iff₀ (Nat.cast_pos.mpr ha)).mpr (by exact_mod_cast hb))
  obtain ⟨K,hk,h⟩ := shell_bound ha hf h₁ h₂
  obtain ⟨C,hc',hd⟩ := volume_decay hk he h
  exact ⟨region_pos hf (by omega) hc hn,region_finite (hd 1 zero_lt_one),C,hc',hd⟩

end BeyondBox.BranchFactors
