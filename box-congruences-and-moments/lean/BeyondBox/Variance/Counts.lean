module

public import BeyondBox.Variance.Moment

/-!
# Nonasymptotic estimates for close pairs and for squares near a boundary
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℝ}

def totalHits (s : Finset ι) (f : ι → ℕ) (u p x : ℝ) := ∑ i ∈ s, hit u p (f i) x

theorem total_good (s : Finset ι) (f : ι → ℕ) (u p : ℝ) : Good (totalHits s f u p) :=
  good_sum (F:=fun i => hit u p (f i)) fun _ _ => good_hit _ _ _

theorem total_avg (h : ∀ i ∈ s, 0 < f i) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : ℝ) :
    avg (totalHits s f u p) = s.card * p := by
  unfold totalHits
  rw [avg_sum (F:=fun i => hit u p (f i))
    (fun _ _ => good_hit _ _ _),sum_congr rfl (fun i hi => avg_hit h₀ h₁ (h i hi) u),
    sum_const,nsmul_eq_mul]

theorem total_moment (h : ∀ i ∈ s, 0 < f i) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : ℝ) :
    moment (totalHits s f u p) (s.card * p) ≤
      3*p*∑ i ∈ s, ∑ j ∈ s, ratio (f i) (f j) := by
  have hb := second (F:=fun i => hit u p (f i)) (s:=s)
    (fun _ _ => good_hit _ _ _) (D:=fun i j => 3*p*ratio (f i) (f j))
    (fun i hi j hj => covariance (h i hi) (h j hj) u h₀ h₁)
  simp_rw [← mul_sum] at hb
  rw [identity (total_good ..),total_avg h h₀ h₁,sub_self,mul_zero,add_zero,
    sub_le_iff_le_add']
  exact hb

def pair (N : ℕ) := totalHits (index N) gap
def edge (N : ℕ) := totalHits (segmentN N) fun i => i^2

def P (N : ℕ) : ℝ := (index N).card

theorem pair_avg (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : ℝ) (N : ℕ) :
    avg (pair N u p) = P N * p :=
  total_avg (fun _ hi => (seg.mp (gap_range hi)).1) h₀ h₁ u

theorem pair_variance (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : ℝ) (N : ℕ) :
    moment (pair N u p) (P N * p) ≤ 192*p*N^2*H (N^2)^4 := by
  refine (total_moment (fun _ hi => (seg.mp (gap_range hi)).1) h₀ h₁ u).trans ?_
  exact (mul_le_mul_of_nonneg_left (gaps N) (by positivity : 0 ≤ 3*p)).trans (by
    exact le_of_eq (by ring))

theorem edge_variance (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : ℝ) (N : ℕ) :
    moment (edge N u p) (N*p) ≤ 12*p*N*H N := by
  have he := total_moment (f:=fun i => i^2) (s:=segmentN N)
    (fun i hi => pow_pos (seg.mp hi).1 _) h₀ h₁ u
  rw [segment_card] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (squares N) (by positivity : 0 ≤ 3*p)).trans
    (le_of_eq (by ring)))

end Variance

end BeyondBox.Pairs
