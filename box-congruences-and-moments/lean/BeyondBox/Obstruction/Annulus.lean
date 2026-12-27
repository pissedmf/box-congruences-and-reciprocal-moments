module

public import BeyondBox.Obstruction.Radii

/-!
# A rational approximant forces an empty closed annulus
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

variable {A z : ℤ} {w : ℕ}

theorem perturb (ht : 0 < t) (ht' : t < 2) (hn : 0 < n)
    (ha : |x - A / (n:ℝ)| ≤ radius t * (n:ℝ)^(-nu t))
    (hw : w ≤ (sample t n)^2) :
    |x*w-A/(n:ℝ)*w| ≤ dilation t (sample t n) / 4 := by
  obtain ⟨hN,_,hs⟩ := sample_bounds ht ht' hn
  have hp : 0 < (sample t n:ℝ)^t := by positivity
  have hw' : (w:ℝ) ≤ (sample t n:ℝ)^2 := by exact_mod_cast hw
  rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (w:ℝ))]
  refine le_trans (mul_le_mul ha hw' (by positivity)
    (mul_nonneg (radius_pos _).le (by positivity))) ?_
  rw [radius,dilation,rpow_neg (by positivity)]
  field_simp
  linarith

theorem annulus (ht : 0 < t) (ht' : t < 2) (hn : 0 < n)
    (ha : |x - A / (n:ℝ)| ≤ radius t * (n:ℝ)^(-nu t))
    (hw : w ≤ (sample t n)^2) (hz : |x*w-z| ≤ 2*dilation t (sample t n)) :
    |x*w-z| < dilation t (sample t n) := by
  obtain ⟨hN,hq,_⟩ := sample_bounds ht ht' hn
  have hp := dilates_pos t hN
  have he := perturb ht ht' hn ha hw
  have hn' : 0 < (n:ℝ) := by positivity
  have hu : 9/4 * dilation t (sample t n) < (n:ℝ)⁻¹ := by
    unfold dilation
    field_simp
    linarith
  have hv := (abs_le.mp he)
  have hm := (abs_le.mp hz)
  have hi : |A/(n:ℝ)*w-z| < (n:ℝ)⁻¹ := by rw [abs_lt]; constructor <;> linarith
  have hr : |((A*w-z*n:ℤ):ℝ)| < 1 := by
    push_cast
    rw [show (A:ℝ)*w-z*n = (A/n*w-z)*n by field_simp,abs_mul,abs_of_pos hn']
    simpa [hn'.ne'] using mul_lt_mul_of_pos_right hi hn'
  have hh : A*w-z*n = 0 := by
    by_contra hnz
    exact hr.not_ge (by exact_mod_cast Int.one_le_abs hnz)
  have hz' : (A:ℝ)/n*w=z := by
    have h' : (A:ℝ)*w-z*n=0 := by exact_mod_cast hh
    rw [div_mul_eq_mul_div,div_eq_iff hn'.ne']
    linarith
  rw [hz'] at he
  linarith

theorem empty (ht : 0 < t) (ht' : t < 2) (hn : 0 < n)
    (ha : |x - A / (n:ℝ)| ≤ radius t * (n:ℝ)^(-nu t)) :
    centered x t 1 (sample t n) = centered x t 2 (sample t n) := by
  have hp := dilates_pos t (sample_bounds ht ht' hn).1
  unfold centered counted
  congr 3
  ext ⟨i,j⟩
  rw [Limit.mem_pairs,Limit.mem_pairs]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hj => ?_
  have hw := (Nat.sub_le (j^2) (i^2)).trans (Nat.pow_le_pow_left hj 2)
  exact exists_congr fun z => ⟨fun h => by linarith,fun h => by
    rw [one_mul]; exact (annulus ht ht' hn ha hw h).le⟩

end Spectrum

end BeyondBox.Pairs
