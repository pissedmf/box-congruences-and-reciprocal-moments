module

public import BeyondBox.Ordinary.Cut

/-!
# The ordinary positive distance distribution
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

def distances (N : ℕ) (s x : ℝ) :=
  (index N).filter fun i => N*displacement x i ≤ s

def mass (N : ℕ) (s x : ℝ) := ((distances N s x).card:ℝ)/N

theorem contains_pairs (hN : 0 < N) (x s : ℝ) :
    distances N s x ⊆ Limit.pairs (Limit.near_zero x s N) N ∧
    Limit.pairs (Limit.near_zero x s N) N ⊆
      distances N s x ∪ (border N s x ×ˢ border N s x) := by
  have hp : 0 < (N:ℝ) := by positivity
  constructor
  · rintro ⟨i,j⟩ hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂,h₃⟩ := index_mem.mp ha
    refine Limit.mem_pairs.mpr ⟨h₁,h₂,h₃,(rewrite_near ha).mpr ⟨0,?_⟩⟩
    rw [Int.cast_zero,sub_zero,le_div_iff₀ hp,mul_comm]
    exact hb
  rintro ⟨i,j⟩ hi
  obtain ⟨h₁,h₂,h₃,hh⟩ := Limit.mem_pairs.mp hi
  have hn : (i,j) ∈ index N := index_mem.mpr ⟨h₁,h₂,h₃⟩
  rw [mem_union,distances,mem_filter,and_iff_right hn]
  by_cases hs : displacement x (i,j) ≤ s/N
  · exact Or.inl (by rw [mul_comm]; exact (le_div_iff₀ hp).mp hs)
  obtain ⟨z,hz⟩ := (rewrite_near hn).mp hh
  obtain ⟨hi,hj⟩ := endpoints (point_range x i) (point_range x j) hz hs
  exact Or.inr (mem_product.mpr ⟨border_mem hN (seg.mpr ⟨h₁,h₂.le.trans h₃⟩) hi,
    border_mem hN (seg.mpr ⟨h₁.trans h₂,h₃⟩) hj⟩)

theorem distances_bounds (hN : 0 < N) (s x : ℝ) :
    Limit.statistic x s N - (near N (s+1) x)^2/N ≤ mass N s x ∧
    mass N s x ≤ Limit.statistic x s N := by
  obtain ⟨hl,hu⟩ := contains_pairs hN x s
  have he := (card_le_card hu).trans (card_union_le _ _)
  rw [card_product,← sq] at he
  unfold mass Limit.statistic
  rw [← near_card,sub_le_iff_le_add,← add_div]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hl) (by positivity)⟩

theorem distance_law (hc : Centered x 1) (hl : Light x) (hs : 0 ≤ s) :
    Tendsto (fun N => mass N s x) atTop (𝓝 s) := by
  rcases hs.eq_or_lt with h | h
  · subst s
    rw [Metric.tendsto_nhds]
    intro ε he
    have hu := standard hc (half_pos he)
    filter_upwards [eventually_gt_atTop 0,hu.eventually (gt_mem_nhds (by linarith : ε/2 < ε))]
      with N hn hh
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold mass; positivity)]
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (distances_bounds hn (ε/2) x).2 hh)
    unfold mass
    gcongr
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans (half_pos he).le⟩
  have hu := standard hc h
  have he := hu.sub (hl (s+1) (by linarith))
  rw [sub_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he hu
    ((eventually_gt_atTop (0:ℕ)).mono fun N hn => (distances_bounds hn s x).1)
    ((eventually_gt_atTop (0:ℕ)).mono fun N hn => (distances_bounds hn s x).2)

end Spectrum

end BeyondBox.Pairs
