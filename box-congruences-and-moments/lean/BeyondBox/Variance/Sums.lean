module

public import BeyondBox.Variance.Covariance
public import BeyondBox.Thin.Harmonic
public import BeyondBox.Thin.Divisors
public import BeyondBox.Limit.Difference

/-!
# Counting positive multiples and reindexing weighted sums
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {N d m n : ℕ}

theorem seg : m ∈ segmentN N ↔ 0 < m ∧ m ≤ N := mem_Icc

theorem inject {ι κ : Type*} {s : Finset ι} {t : Finset κ} {f : ι → ℝ} {g : κ → ℝ}
    (e : ι → κ) (hi : Set.InjOn e s) (hm : Set.MapsTo e s t)
    (hg : ∀ i ∈ t, 0 ≤ g i) (he : ∀ i ∈ s, f i ≤ g (e i)) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  refine (sum_le_sum he).trans ?_
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg
    (image_subset_iff.mpr hm) (fun i h _ => hg i h)

theorem multiples (hd : 0 < d) (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ segmentN N, (if d ∣ n then f n else 0) =
      ∑ j ∈ segmentN (N/d), f (d*j) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => d*j) ?_ ?_ ?_ (by intros; rfl)
  · intro j hj
    obtain ⟨hp,hl⟩ := seg.mp hj
    exact mem_filter.mpr ⟨seg.mpr ⟨by positivity,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hl⟩,dvd_mul_right _ _⟩
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  intro n hn
  obtain ⟨hn,hv⟩ := mem_filter.mp hn
  obtain ⟨k,rfl⟩ := hv
  obtain ⟨hp,hl⟩ := seg.mp hn
  exact ⟨k,seg.mpr ⟨Nat.pos_of_mul_pos_left hp, (Nat.le_div_iff_mul_le hd).mpr
    (by rwa [mul_comm])⟩,rfl⟩

theorem divisor_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ segmentN N, ∑ d ∈ n.divisors, f d n =
      ∑ d ∈ segmentN N, ∑ j ∈ segmentN (N/d), f d (d*j) := by
  have h (n : ℕ) (hn : n ∈ segmentN N) :
      n.divisors = (segmentN N).filter (· ∣ n) := by
    obtain ⟨hp,hl⟩ := seg.mp hn
    ext d
    rw [Nat.mem_divisors,mem_filter,seg]
    exact ⟨fun hh => ⟨⟨Nat.pos_of_dvd_of_pos hh.1 hp,(Nat.le_of_dvd hp hh.1).trans hl⟩,hh.1⟩,
      fun hh => ⟨hh.2,hp.ne'⟩⟩
  trans ∑ n ∈ segmentN N, ∑ d ∈ segmentN N, if d ∣ n then f d n else 0
  · exact sum_congr rfl fun n hn => by rw [h n hn,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun d hd => multiples (seg.mp hd).1 N (f d)

def H (N : ℕ) := ∑ i ∈ segmentN N, (1:ℝ)/i

theorem H_nn (N : ℕ) : 0 ≤ H N := sum_nonneg fun _ _ => by positivity

theorem H_mono {X Y : ℕ} (h : X ≤ Y) : H X ≤ H Y :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) fun _ _ _ => by positivity

theorem H_le (N : ℕ) : H N ≤ 2*log (1+N) := by
  rw [H,segmentN,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  push_cast
  exact Thin.harmonic N

end Variance

end BeyondBox.Pairs
