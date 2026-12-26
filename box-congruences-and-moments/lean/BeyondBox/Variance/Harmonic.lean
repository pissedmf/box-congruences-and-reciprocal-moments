module

public import BeyondBox.Variance.Sums

/-!
# Harmonic sums of ordinary and restricted divisor functions
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {N d m n : ℕ}

def small (R n : ℕ) : ℝ := (n.divisors.filter (· ≤ R)).card

def divs (n : ℕ) : ℝ := n.divisors.card

theorem divs_nn (n : ℕ) : 0 ≤ divs n := by unfold divs; positivity
theorem small_nn (R n : ℕ) : 0 ≤ small R n := by unfold small; positivity

theorem divs_mul (m n : ℕ) : divs (m*n) ≤ divs m * divs n := by
  simpa only [Thin.tau_empty,divs] using Thin.tau_mul ∅ m n

theorem small_mul (R m n : ℕ) : small R (m*n) ≤ small R m * small R n := by
  let D (i : ℕ) := i.divisors.filter (· ≤ R)
  have h : D (m*n) ⊆ (D m ×ˢ D n).image (fun x => x.1*x.2) := by
    intro d hd
    obtain ⟨he,hl⟩ := mem_filter.mp hd
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp he
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    have hp := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha,left_ne_zero_of_mul hn⟩,
        (Nat.le_of_dvd hp (dvd_mul_right a b)).trans hl⟩,
       mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul hn⟩,
        (Nat.le_of_dvd hp (dvd_mul_left b a)).trans hl⟩⟩,rfl⟩
  have he := (card_le_card h).trans card_image_le
  rw [card_product] at he
  unfold small
  exact_mod_cast he

theorem small_eq (R n : ℕ) : small R n = ∑ d ∈ n.divisors, if d ≤ R then (1:ℝ) else 0 := by
  rw [sum_boole,small]

theorem restricted (R N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ segmentN N, small R n * f n ≤ ∑ d ∈ segmentN R, ∑ j ∈ segmentN (N/d), f (d*j) := by
  simp_rw [small_eq,sum_mul,ite_mul,one_mul,zero_mul]
  rw [divisor_sum N (fun d n => if d ≤ R then f n else 0)]
  simp_rw [← ite_sum_zero,← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sum_nonneg fun _ _ => hf _)
  intro d hd
  exact seg.mpr ⟨(seg.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩

theorem small_mean (R N : ℕ) : ∑ i ∈ segmentN N, small R i ≤ N*H R := by
  have h := restricted R N (fun _ => 1) fun _ => zero_le_one
  simp only [mul_one,sum_const,segment_card,nsmul_eq_mul] at h
  rw [H,mul_sum]
  refine h.trans (sum_le_sum fun d _ => ?_)
  rw [← mul_div_assoc,mul_one]
  exact Nat.cast_div_le

theorem small_harmonic (R N : ℕ) : ∑ i ∈ segmentN N, small R i / i ≤ H R * H N := by
  have h := restricted R N (fun n => 1/n) fun _ => by positivity
  simp only [← mul_div_assoc, mul_one, Nat.cast_mul] at h
  rw [H,sum_mul]
  refine h.trans (sum_le_sum fun d _ => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H_mono (Nat.div_le_self N d))
    (by positivity : 0 ≤ (1:ℝ)/d))
  rw [H,mul_sum]
  exact sum_le_sum fun i _ => by rw [div_mul_div_comm,one_mul]

end Variance

end BeyondBox.Pairs
