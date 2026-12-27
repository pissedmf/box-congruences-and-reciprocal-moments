module

public import BeyondBox.PowerProbability.Ratios

/-!
# Uniform lower bound for hitting within one block
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

def hits (t : Finset ℕ) (γ : UnitAddCircle) (u : ℝ) :=
  ⋃ n ∈ t, hit n γ u

theorem hits_meas (t : Finset ℕ) (γ : UnitAddCircle) (u : ℝ) :
    MeasurableSet (hits t γ u) :=
  t.measurableSet_biUnion fun _ _ => hit_meas _ _ _

theorem hits_mem {t : Finset ℕ} {x γ : UnitAddCircle} {u : ℝ} :
    x ∈ hits t γ u ↔ ∃ n ∈ t, dist (n • x) γ < u :=
  by simp only [hits, Set.mem_iUnion, hit, mem_pull, mem_ball, exists_prop]

variable {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {t : Finset ℕ} (ht : ∀ n ∈ t, 0 < n ∧ Supported (s : Set ℕ) n)
    (γ : UnitAddCircle) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hsize : 1 ≤ t.card * u)

include hs ht hu hu' hsize in
theorem block_hit :
    1 / (1 + eulerBound s ^ 2) ≤ volume.real (hits t γ (u / 2)) := by
  let A := fun n => hit n γ (u / 2)
  refine union_lower t A (fun _ => hit_meas _ _ _) (zero_lt_one.trans_le hsize)
    (by positivity) ?_ ?_
  · have he (n : ℕ) (hn : n ∈ t) : volume.real (A n) = u := by
      unfold A
      rw [hit_vol (ht n hn).1 _ (by positivity) (by linarith)]
      ring
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  · have hr (n : ℕ) (hn : n ∈ t) :
        ∑ m ∈ t, volume.real (A n ∩ A m) ≤ (t.card * u + eulerBound s ^ 2) * u := by
      refine (sum_le_sum fun m hm => pair_bound (ht _ hn).1 (ht _ hm).1 γ hu.le).trans ?_
      rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add_right
        (ratio_row hs (ht n hn).1 (ht n hn).2 t ht) _) hu.le
    refine (sum_le_sum hr).trans ?_
    rw [sum_const, nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hsize
      (show 0 ≤ (t.card : ℝ) * u * eulerBound s ^ 2 by positivity)]

def gain (s : Finset ℕ) := (1 / (1 + eulerBound s ^ 2)) / 2

theorem gain_pos (s : Finset ℕ) : 0 < gain s := by
  unfold gain
  positivity

theorem gain_le (s : Finset ℕ) : gain s ≤ 1 := by
  have h := one_div_le_one_div_of_le zero_lt_one
    (show 1 ≤ 1 + eulerBound s ^ 2 by linarith [sq_nonneg (eulerBound s)])
  unfold gain
  linarith

include hs ht hu hu' hsize in
theorem block_hit_tail {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    (hmesh : ∀ n ∈ t, 2 * (n : ℝ) ≤ q * u)
    {E : Set UnitAddCircle} (hE : MeasurableSet E) :
    gain s * volume.real E ≤ volume.real (pull a (hits t γ u) ∩ pull q E) := by
  refine lower_grid hq ha (hits_meas _ _ _) hE fun z => ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (block_hit hs ht γ hu hu' hsize) (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg q)) (gridCount_cover hq z ?_)
  intro x hx y hy
  obtain ⟨n, hn, hnx⟩ := hits_mem.mp hx
  refine hits_mem.mpr ⟨n, hn, ?_⟩
  have h : (n : ℝ) * (1 / q) ≤ u / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity : (0:ℝ) < q) (by norm_num)]
    linarith [hmesh n hn]
  have hd := (dist_nsmul n x y).trans
    ((mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg _)).trans h)
  rw [dist_comm] at hd
  exact (dist_triangle _ (n • x) _).trans_lt (by linarith)

end BeyondBox.PowerProbability
