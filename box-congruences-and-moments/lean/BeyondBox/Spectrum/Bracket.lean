module

public import BeyondBox.Spectrum.Scale

/-!
# Comparison of a size and a width with adjacent grid points
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

theorem bracket (hg : 1 < γ) (h₂ : γ ≤ 2) (hp : 0 < p) (hq : p ≤ 1/4)
    (ht : γ*p⁻¹ ≤ X) :
    ∃ i ∈ mesh γ X, i+1 ∈ mesh γ X ∧ width γ (i+1) ≤ p ∧ p ≤ width γ i ∧
      p ≤ γ * width γ (i+1) ∧ width γ i ≤ γ*p := by
  have h₀ := zero_lt_one.trans hg
  have he : 4 ≤ p⁻¹ := by rw [← one_div,le_div_iff₀ hp]; linarith
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near (by linarith : 1 ≤ p⁻¹) hg
  rw [pow_succ] at hj
  have hl : 2 ≤ γ^i := by nlinarith [pow_pos h₀ i]
  have ha : γ^i * γ ≤ X := (mul_le_mul_of_nonneg_right hi h₀.le).trans (by rwa [mul_comm])
  have hb := (inv_le_inv₀ (inv_pos.mpr hp) (pow_pos h₀ i)).mpr hi
  rw [inv_inv] at hb
  have hc := (inv_le_inv₀ (by positivity : 0 < γ^i*γ) (inv_pos.mpr hp)).mpr hj.le
  rw [inv_inv] at hc
  refine ⟨i,(mesh_iff hg).mpr ⟨hl,by nlinarith⟩,
    (mesh_iff hg).mpr (by rw [pow_succ]; exact ⟨by nlinarith,ha⟩),?_⟩
  simp only [width,pow_succ,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ h₀.ne',one_mul]
  exact ⟨by rwa [mul_inv_rev] at hc,hb,hb,by
    rw [mul_inv_rev,← div_eq_inv_mul] at hc
    exact (div_le_iff₀ h₀).mp hc |>.trans_eq (mul_comm ..)⟩

theorem goodAt.bounds {neg : Bool} (h : goodAt x γ δ neg m i)
    (hg : 1 < γ) (hδ : 1 ≤ δ*(size γ m:ℝ)) :
    (1/2-2*δ)*((size γ m:ℝ)^2 * width γ i) ≤ C neg (size γ m) (width γ i) x ∧
    C neg (size γ m) (width γ i) x ≤ (1/2+2*δ)*((size γ m:ℝ)^2 * width γ i) := by
  have hs : 0 < (size γ m:ℝ) := by exact_mod_cast size_pos hg _
  have hp := width_pos hg i
  change ¬ _ ≤ |C neg (size γ m) (width γ i) x - _| at h
  rw [not_le,abs_lt,P_eq] at h
  have he := mul_le_mul_of_nonneg_right hδ (mul_pos hs hp).le
  constructor <;> linarith [mul_pos hs hp]

theorem sized_bounds (hg : 1 < γ) (hl : γ^j ≤ N) (hu : N < γ^(j+1))
    (hr : (size γ (j+1):ℝ) ≤ γ*γ^(j+1)) :
    size γ j ≤ N ∧ N ≤ size γ (j+1) ∧ (N:ℝ) ≤ γ*(size γ j:ℝ) ∧
    (size γ (j+1):ℝ) ≤ γ^2*N := by
  have hp := zero_lt_one.trans hg
  rw [pow_succ'] at hu hr
  exact ⟨Nat.ceil_le.mpr hl,Nat.cast_le.mp (hu.le.trans (by rw [← pow_succ']; exact Nat.le_ceil _)),
    hu.le.trans (mul_le_mul_of_nonneg_left (grid_size hg j).1 hp.le),
    hr.trans (by rw [← mul_assoc,← sq]; gcongr)⟩

end Spectrum

end BeyondBox.Pairs
