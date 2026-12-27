module

public import BeyondBox.DivisorPoisson.Inputs
public import BeyondBox.DivisorPoisson.Pattern
public import BeyondBox.DivisorPoisson.Scale

/-!
# The logarithmic prime blocks, their cutoff and reciprocal mass
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real DivisorProfile

namespace Rates

variable {r J : ℕ} {b C c X : ℝ} (p : Rates r b C)

def edge (X : ℝ) (j : ℕ) := log X * exp (-p.B * j)

def block (X : ℝ) (j : Fin J) : Finset ℕ :=
  if j ∈ p.active J then primeRange (p.edge X (j.val+1)) (p.edge X j.val) else ∅

def loss := p.B / (p.m+24 : ℝ)

def cap (X : ℝ) (J : ℕ) := log X * exp (-p.loss * J)

theorem loss_pos : 0 < p.loss := div_pos p.hB (by positivity)

theorem edge_pos (hX : 1 < X) (j : ℕ) : 0 < p.edge X j :=
  mul_pos (log_pos hX) (exp_pos _)

theorem edge_anti (hX : 1 < X) : Antitone (p.edge X) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hij) (neg_nonpos.mpr p.hB.le))) (log_pos hX).le

theorem edge_cap (hX : 1 < X) (J : ℕ) : p.edge X J ≤ p.cap X J := by
  have hl : p.loss ≤ p.B := div_le_self p.hB.le (by linarith [Nat.cast_nonneg (α := ℝ) p.m])
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hl) (Nat.cast_nonneg J))) (log_pos hX).le

theorem cap_le (hX : 1 < X) (J : ℕ) : p.cap X J ≤ log X :=
  mul_le_of_le_one_right (log_pos hX).le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.loss_pos.le) (Nat.cast_nonneg J)))

theorem block_mem {j : Fin J} {q : ℕ} (hq : q ∈ p.block X j) :
    j ∈ p.active J ∧ q.Prime ∧ p.edge X (j.val+1) < log q ∧ log q ≤ p.edge X j.val := by
  unfold block at hq
  split at hq
  · exact ⟨by assumption,mem_primeRange.mp hq⟩
  · simp at hq

theorem block_prime (hX : 1 < X) (j : Fin J) (q : ℕ) (hq : q ∈ p.block X j) :
    q.Prime ∧ log q ≤ p.cap X J := by
  obtain ⟨hj,hpr,-,hu⟩ := p.block_mem hq
  refine ⟨hpr,hu.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (log_pos hX).le)⟩
  have hh : (J:ℝ) ≤ (p.m+24 : ℝ) * j.val := by exact_mod_cast (p.mem_active j).mp hj
  have hl : p.loss * J ≤ p.B * j.val := by
    rw [loss, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hh p.hB.le]
  linarith

theorem block_disjoint (hX : 1 < X) (J : ℕ) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin J))) (p.block X : Blocks J) := by
  have aux {i j : Fin J} (h : i < j) : Disjoint (p.block X i) (p.block X j) := by
    refine disjoint_left.mpr fun q hi hj => ?_
    exact (p.block_mem hi).2.2.1.not_ge
      ((p.block_mem hj).2.2.2.trans (p.edge_anti hX (show i.val+1 ≤ j.val from h)))
  intro i _ j _ hij
  exact (lt_or_gt_of_ne hij).elim aux (fun h => (aux h).symm)

theorem block_harmonic (H : Harper C c) (hX : 1 < X) (hl : log 100 ≤ p.edge X J)
    {j : Fin J} (hj : j ∈ p.active J) : |harmonic (p.block X j) - p.B| ≤ C := by
  have h := H.ordinary _ _ (hl.trans (p.edge_anti hX (Nat.succ_le_of_lt j.isLt)))
    (p.edge_anti hX (Nat.le_succ _))
  rw [block, ite_eq_left hj]
  have he : log (p.edge X j.val) - log (p.edge X (j.val+1)) = p.B := by
    simp only [edge, log_mul (log_pos hX).ne' (exp_pos _).ne', log_exp, Nat.cast_add, Nat.cast_one]
    ring
  rwa [he] at h

theorem total_harmonic (H : Harper C c) (hX : 1 < X) (hl : log 100 ≤ p.edge X J) :
    harmonic (allPrimes (p.block X : Blocks J)) ≤ J * (p.B+C) := by
  rw [harmonic, allPrimes, sum_biUnion (p.block_disjoint hX J)]
  have hh (j : Fin J) (_ : j ∈ univ) : harmonic (p.block X j) ≤ p.B+C := by
    by_cases hj : j ∈ p.active J
    · linarith [(abs_le.mp (p.block_harmonic H hX hl hj)).2]
    · rw [block, ite_eq_right hj, harmonic, sum_empty]
      exact add_nonneg p.hB.le p.hC
  exact (sum_le_sum hh).trans (by simp [mul_add])

theorem total_square (H : Harper C c) (hX : 1 < X) (hl : log 100 ≤ p.edge X J) :
    squareCost (allPrimes (p.block X : Blocks J)) ≤
      J * (p.B+C) * exp (-p.edge X J) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.total_harmonic H hX hl) (exp_pos _).le)
  rw [squareCost,harmonic,sum_mul]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨j,-,hj⟩ := mem_biUnion.mp hq
  obtain ⟨-,hpr,hl',-⟩ := p.block_mem hj
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hpr.pos
  have hu := exp_le_exp.mpr (neg_le_neg
    ((p.edge_anti hX (Nat.succ_le_of_lt j.isLt)).trans hl'.le))
  rw [exp_neg,exp_log hqp] at hu
  rw [sq,mul_inv]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end Rates

end BeyondBox.DivisorPoisson
