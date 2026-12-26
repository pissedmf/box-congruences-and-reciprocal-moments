module

public import BeyondBox.Gauge.Content

/-!
# A discrepancy forces a full neighbourhood of nearby discrepancies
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

theorem transport (h : |x-y| *(N:ℝ)^2 ≤ r) (u p : ℝ) :
    pair N u p x ≤ pair N (u-r) (p+2*r) y := by
  refine pair_mono le_rfl ?_
  rintro i hi ⟨z,hz⟩
  have he : |(x-y)*gap i| ≤ r := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (gap i))]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (seg.mp (gap_range hi)).2 :
      (gap i:ℝ) ≤ (N:ℝ)^2) (abs_nonneg _)).trans h
  rw [abs_le] at he
  exact ⟨z,by rw [Set.mem_Ico]; constructor <;> linarith [hz.1,hz.2]⟩

def halo (N : ℕ) (u p δ : ℝ) :=
  let r := δ*p/8
  bad N (u-r) (p+2*r) (δ*N^2*p/2) ∪ bad N (u+r) (p-2*r) (δ*N^2*p/2)

theorem halo_mem (hd : 0 < δ) (hp : 0 < p) (hx : x ∈ bad N u p (δ*N^2*p))
    (hy : |x-y| ≤ (δ*p/8)/N^2) : y ∈ halo N u p δ := by
  have he := mul_le_of_le_div₀ (by positivity) (by positivity) hy
  have ha := mul_le_mul_of_nonneg_right (P_bound N) (mul_pos hd hp).le
  have hb : 0 ≤ δ*(N:ℝ)^2*p := by positivity
  change δ*N^2*p ≤ |pair N u p x - P N*p| at hx
  rcases le_abs.mp hx with h | h
  · left
    simp only [Variance.bad,Set.mem_ofPred_eq,le_abs]
    left
    linarith [transport he u p]
  right
  simp only [Variance.bad,Set.mem_ofPred_eq,le_abs]
  right
  rw [abs_sub_comm] at he
  have hh := transport he (u+δ*p/8) (p-2*(δ*p/8))
  rw [add_sub_cancel_right,sub_add_cancel] at hh
  linarith

theorem halo_bound (hd : 0 < δ) (hd' : δ ≤ 1) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hN : 0 < N) (u : ℝ) :
    law.real (halo N u p δ) ≤ 4096*H (N^2)^4/(δ^2*N^2*p) := by
  have he (v q : ℝ) (hl : 0 ≤ q) (hu : q ≤ 2*p) :
      law.real (bad N v q (δ*N^2*p/2)) ≤ 2048*H (N^2)^4/(δ^2*N^2*p) := by
    refine (ordinary_bound hl (by linarith) (by positivity : 0 < δ*N^2*p/2) v N).trans ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_right (by linarith : 768*q ≤ 2048*p)
      (by positivity : 0 ≤ H (N^2)^4)]
  have hh := mul_le_mul_of_nonneg_right hd' hp.le
  have hx := mul_pos hd hp
  unfold halo
  dsimp
  refine (measureReal_union_le ..).trans ?_
  refine (add_le_add (he _ _ (by positivity) (by linarith))
    (he _ _ (by linarith) (by linarith))).trans ?_
  exact le_of_eq (by ring)

end Spectrum

end BeyondBox.Pairs
