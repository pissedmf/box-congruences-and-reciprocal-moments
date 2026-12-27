module

public import BeyondBox.CrossModuli.Budget

/-!
# Simultaneous thresholds for all root labels
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.CrossModuli

open scoped Topology


variable {ι : Type*} [Fintype ι] {r : ι → ℕ → ℕ} {L : ℕ}

structure Family (r : ι → ℕ → ℕ) (L : ℕ) where
  c : ι → ℝ
  M : ℝ
  R : ℕ → ℝ
  pos : ∀ i, 0 < c i
  start : ∀ i T, M ≤ T → c i * T ≤ total (r i) L T
  hit : ∀ i T, M ≤ T → ∀ p : ℕ, p.Prime → L < p →
    divisible (r i) L T p ≤ R p * total (r i) L T
  budget : Budget L R

private theorem extend {x U : ℝ} {p N : ℕ} (hp : p.Prime)
    (hu : 1 ≤ U) (hx : U * ((N:ℝ)+1) ≤ x) :
    U ≤ x ∧ (p ≤ N → U ≤ x/p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu' : 0 ≤ U := zero_le_one.trans hu
  refine ⟨(le_mul_of_one_le_right hu' (by simp)).trans hx,fun h => ?_⟩
  apply (le_div_iff₀ hp').mpr
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ_of_le h) :
    (p:ℝ) ≤ (N:ℝ)+1) hu').trans hx

theorem family (h : Tail L 16) (hm : ∀ i, FrobenianMean (r i))
    (hb : ∀ i p, p.Prime → L < p → r i p ≤ 4) : Nonempty (Family r L) := by
  choose c U hc using fun i => (hm i).regular L
  choose D hD hd using fun i => (hc i).bounds
  let C := 16 + ∑ i, D i
  have hδ (i) : 0 ≤ D i := by linarith [hD i]
  have hC : 16 ≤ C := le_add_of_nonneg_right (sum_nonneg fun i _ => hδ i)
  have hle (i) : D i ≤ C := by
    exact (single_le_sum (f:=D) (fun j _ => hδ j) (mem_univ i)).trans
      (le_add_of_nonneg_left (by norm_num))
  obtain ⟨N,hN⟩ := (eventual_tail C).exists
  let f := fun i => U i * ((N:ℝ)+1)
  let M := ∑ i, f i
  have hM (i) : f i ≤ M := by
    apply single_le_sum _ (mem_univ i)
    intro j _
    have hu := (hc j).start
    exact mul_nonneg (zero_le_one.trans hu) (by positivity)
  refine ⟨c,M,rate C N,fun i => (hc i).positive,?_,?_,combine h hC hN⟩
  · intro i T hT
    exact (hc i).lower T (extend Nat.prime_two (hc i).start ((hM i).trans hT)).1
  · intro i T hT p hp hL
    obtain ⟨hu,hv⟩ := extend hp (hc i).start ((hM i).trans hT)
    obtain ⟨ha,hb'⟩ := hd i p T hp (hb i p hp hL) hu
    rw [rate]
    split
    · rename_i h
      exact hb' (hv h)
    · exact ha.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hle i) (by positivity)) (total_nonneg ..))

end BeyondBox.CrossModuli
