module

public import BeyondBox.BilliardTable.Kernel

/-!
# Two simultaneous restrictions on nonnegative Poisson bridges
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw

variable {j r h m : ℕ} {A : ℝ}

theorem bridge_cost_fixed (b : Ballot A) (s : Finset (Counts (j+r)))
    (hs : ∀ n ∈ s, Return n ∧ height n j = h) :
    ∑ n ∈ s, weight n * cost n j ≤
      decay (j+r) * (4 * A^2 * (decay j + decay r) * geo (1/2) h +
        A * geo (exp (-1/8000)) r * geo (exp (-1/200)) h) := by
  obtain ⟨h₁, h₂⟩ := bridge_split b s hs
  have hA : 0 ≤ A := zero_le_one.trans b.large
  have hj := decay_pos j
  have hr := decay_pos r
  have hc : ∑ n ∈ s, weight n * cost n j =
      (∑ n ∈ s, weight n) * (1 / (2:ℝ)^h + penalty r h) := by
    rw [sum_mul]
    exact sum_congr rfl fun n hn => by rw [cost, visit, (hs n hn).2, Nat.add_sub_cancel_left]
  rw [hc, mul_add, mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    have he := mul_le_mul_of_nonneg_right (decay_pair j r)
      (show 0 ≤ A^2 * (((h:ℝ)+1)^2 * (1 / (2:ℝ)^h)) by positivity)
    rw [geo, one_div_pow]
    linarith only [he]
  refine (mul_le_mul_of_nonneg_right h₂ (penalty_pos _ _).le).trans ?_
  rw [penalty, mul_assoc _ (exp _) _, ← exp_add,
    show (r / 8000 - h / 100 : ℝ) + (h / 200 - r / 4000) =
      r * (-1/8000) + h * (-1/200) by ring, exp_add, exp_natCast_mul, exp_natCast_mul]
  have he := mul_le_mul (decay_ratio j r)
    (show (h:ℝ) + 1 ≤ ((h:ℝ) + 1)^2 by nlinarith) (by positivity)
    (by have := decay_pos (j+r); positivity)
  have hw := mul_le_mul_of_nonneg_right he
    (show 0 ≤ A * (exp (-1/8000)^r * exp (-1/200)^h) by positivity)
  unfold geo
  linarith only [hw]

theorem bridge_cost (b : Ballot A) (s : Finset (Counts m))
    (hs : ∀ n ∈ s, Return n) (hj : j ≤ m) :
    ∑ n ∈ s, weight n * cost n j ≤ decay m * pitch m j A := by
  let t := s.image (fun n => height n j)
  have hmem : ∀ n ∈ s, height n j ∈ t := fun _ hn => mem_image_of_mem _ hn
  rw [← sum_fiberwise_of_maps_to hmem]
  have hbound (h : ℕ) (_ : h ∈ t) :
      ∑ n ∈ s with height n j = h, weight n * cost n j ≤
        decay m * (4 * A^2 * (decay j + decay (m-j)) * geo (1/2) h +
          A * geo (exp (-1/8000)) (m-j) * geo (exp (-1/200)) h) := by
    generalize hr : m - j = r
    have hmr : m = j+r := by omega
    subst m
    exact bridge_cost_fixed b _ fun n hn =>
      ⟨hs n (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩
  refine (sum_le_sum hbound).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hp := decay_pos j
  have hq := decay_pos (m-j)
  have hA := zero_le_one.trans b.large
  have hg := geo_nonneg (exp_pos (-1/8000)).le (m-j)
  apply mul_le_mul_of_nonneg_left _ (decay_pos _).le
  exact add_le_add (mul_le_mul_of_nonneg_left ((geo_sum (by norm_num) (by norm_num)).sum_le_tsum
    _ (fun i _ => geo_nonneg (by norm_num) i)) (by positivity))
    (mul_le_mul_of_nonneg_left ((exp_geo (by norm_num)).sum_le_tsum
      _ (fun i _ => geo_nonneg (exp_pos _).le i)) (by positivity))

def score {m : ℕ} (n : Counts m) := ∑ j ∈ range (m+1), cost n j

theorem score_nonneg (n : Counts m) : 0 ≤ score n :=
  sum_nonneg fun _ _ => (cost_pos _ _).le

theorem score_bound (b : Ballot A) (s : Finset (Counts m))
    (hs : ∀ n ∈ s, Return n) :
    ∑ n ∈ s, weight n * score n ≤ decay m * budget A := by
  simp only [score, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun j hj => bridge_cost b s hs
    (Nat.le_of_lt_succ (mem_range.mp hj)))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (pitch_sum (zero_le_one.trans b.large) m) (decay_pos m).le

theorem score_excursion {n : Counts m} (hn : Return n) {K : ℝ} (hk : 1 ≤ K)
    (hs : score n ≤ K) : Excursion (200*K) n := by
  refine ⟨⟨hn.1, ?_⟩, hn.2, ?_⟩
  · intro j hj
    have he := single_le_sum (fun k _ => (cost_pos n k).le)
      (mem_range.mpr (Nat.lt_succ_of_le hj))
    have hp := (le_add_of_nonneg_left (visit_pos n j).le).trans (he.trans hs)
    unfold penalty at hp
    linarith [add_one_le_exp ((height n j : ℝ) / 200 - (m-j : ℕ) / 4000)]
  refine le_trans ?_ (show score n ≤ 200*K by linarith)
  exact sum_le_sum fun j _ => le_add_of_nonneg_right (penalty_pos _ _).le

theorem excursions (b : Ballot A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m, ∃ s : Finset (Counts m), (∀ n ∈ s, Excursion C n) ∧
      decay m / (2*A) ≤ ∑ n ∈ s, weight n := by
  have hA : 0 < A := zero_lt_one.trans_le b.large
  let K := max 1 (2 * A * budget A)
  have hk : 1 ≤ K := le_max_left _ _
  have hp : 0 < K := zero_lt_one.trans_le hk
  refine ⟨200*K, by linarith, fun m => ?_⟩
  obtain ⟨s,hs,hl⟩ := b.bridge m
  let t := s.filter fun n => score n ≤ K
  refine ⟨t, fun n hn => score_excursion (hs n (mem_filter.mp hn).1) hk
    (mem_filter.mp hn).2, ?_⟩
  have ht : t ⊆ s := filter_subset _ _
  have hu : K * ∑ n ∈ s \ t, weight n ≤ decay m * budget A := by
    rw [mul_sum]
    refine le_trans ?_ (score_bound b s hs)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show s \ t ⊆ s from sdiff_subset)
      fun n _ _ => mul_nonneg (weight_pos n).le (score_nonneg n))
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn,ht⟩ := mem_sdiff.mp hn
    have hk : K ≤ score n := le_of_not_ge (fun h => ht (mem_filter.mpr ⟨hn,h⟩))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hk (weight_pos n).le
  rw [sum_sdiff_eq_sub ht] at hu
  have he : ∑ n ∈ s, weight n - ∑ n ∈ t, weight n ≤ decay m / (2*A) := by
    apply le_of_mul_le_mul_left _ hp
    apply hu.trans
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right (show 2*A*budget A ≤ K from le_max_right _ _)
      (decay_pos m).le
    linarith
  have hr : decay m / A = 2 * (decay m / (2*A)) := by field_simp
  linarith

end BeyondBox.BilliardTable
