module

public import BeyondBox.Ordinary.Simultaneous
public import BoxMoments.Widths.Loss

/-!
# How many distinct pairs can have congruent squares?
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Multiplicity

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

open Spectrum Correlation

variable {d e w g q v G : ℕ} {B A : ℝ}

def same (q i j : ℕ) := i^2 ≡ j^2 [MOD q]

def starts (N q : ℕ) := (segmentN N ×ˢ segmentN N).filter fun z =>
  z.1 ≠ z.2 ∧ same q z.1 z.2

def increasing (N q : ℕ) := (index N).filter fun z => q ∣ gap z

theorem starts_cover (N q : ℕ) :
    starts N q ⊆ increasing N q ∪ (increasing N q).image Prod.swap := by
  rintro ⟨i,j⟩ hi
  rw [starts,mem_filter,mem_product,seg,seg] at hi
  have he {i j : ℕ} (h : i < j) (hp : 0 < i) (hl : j ≤ N)
      (hg : i^2 ≡ j^2 [MOD q]) : (i,j) ∈ increasing N q :=
    mem_filter.mpr ⟨index_mem.mpr ⟨hp,h,hl⟩,
      (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left h.le 2)).mp hg⟩
  rw [mem_union]
  rcases lt_or_gt_of_ne hi.2.1 with h | h
  · exact Or.inl (he h hi.1.1.1 hi.1.2.2 hi.2.2)
  exact Or.inr (mem_image.mpr ⟨(j,i),he h hi.1.2.1 hi.1.1.2 hi.2.2.symm,rfl⟩)

theorem divisor_fiber (N w : ℕ) : ((index N).filter fun z => gap z = w).card ≤
    w.divisors.card := by
  refine card_le_card_of_injOn (fun z => z.2-z.1) ?_ ?_
  · rintro ⟨i,j⟩ hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have h := (index_mem.mp hi).2.1
    rw [mem_coe,Nat.mem_divisors,← he]
    exact ⟨by rw [gap,Limit.diff h]; exact dvd_mul_right _ _,(seg.mp (gap_range hi)).1.ne'⟩
  rintro ⟨i,j⟩ hi ⟨a,b⟩ hj h
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hj,he'⟩ := mem_filter.mp hj
  have hii : i < j := (index_mem.mp hi).2.1
  have hjj : a < b := (index_mem.mp hj).2.1
  have heq := he.trans he'.symm
  simp only [gap,Limit.diff hii,Limit.diff hjj] at heq
  change j-i = b-a at h
  rw [← h] at heq
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j-i) heq
  simp only [Prod.mk.injEq]
  omega

def Few (N : ℕ) (A : ℝ) := ∀ w ∈ segmentN (N^2), divs w ≤ A

theorem pair_cost (hq : 0 < q) (ha : Few N A) :
    ((starts N q).card:ℝ) ≤ 2*((N:ℝ)^2/q*A) := by
  have he : increasing N q ⊆ (segmentN (N^2/q)).biUnion
      fun d => (index N).filter fun z => gap z = q*d := by
    intro z hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨hp,hl⟩ := seg.mp (gap_range hz)
    exact mem_biUnion.mpr ⟨gap z/q,seg.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) hq,
      Nat.div_le_div_right hl⟩,mem_filter.mpr ⟨hz,(Nat.mul_div_cancel' hd).symm⟩⟩
  have hb : ((increasing N q).card:ℝ) ≤ (N:ℝ)^2/q*A := by
    have hh := (card_le_card he).trans card_biUnion_le
    have hu := Nat.cast_le (α:=ℝ) |>.mpr hh
    rw [Nat.cast_sum] at hu
    refine hu.trans ?_
    have hp (d : ℕ) (hd : d ∈ segmentN (N^2/q)) :
        (((index N).filter fun z => gap z = q*d).card:ℝ) ≤ A := by
      obtain ⟨hd,hl⟩ := seg.mp hd
      exact (Nat.cast_le.mpr (divisor_fiber ..)).trans (ha _ (seg.mpr ⟨by positivity,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp hl⟩))
    refine (sum_le_sum hp).trans ?_
    rw [sum_const,nsmul_eq_mul,segment_card,← Nat.cast_pow]
    by_cases hn : 0 < N
    · have ht := (divs_nn _).trans (ha 1 (seg.mpr ⟨by decide,by exact Nat.one_le_pow 2 N hn⟩))
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le ht
    simp [Nat.eq_zero_of_not_pos hn]
  have hh := (card_le_card (starts_cover N q)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hl := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_add] at hl
  linarith

end Multiplicity

end BeyondBox.Pairs
