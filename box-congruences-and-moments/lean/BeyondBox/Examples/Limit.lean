module

public import BeyondBox.Examples.Chain

/-!
# Existence of a real limit with a two-denominator error bound
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

def tracks (α : ℝ) (f : ℕ → ℚ) :=
  ∀ n, |α-(f n:ℝ)| ≤ 2/(Q f n*Q f (n+1))

variable (h : Chain f)
include h

theorem Chain.distance (n m : ℕ) :
    |(f (n+m):ℝ)-(f n:ℝ)| ≤ 2/(Q f n*Q f (n+1)) := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.add_zero,sub_self,abs_zero]
    exact div_nonneg (by norm_num) (mul_pos (qpos _ _) (qpos _ _)).le
  | succ m ih =>
    rw [show n+(m+1)=n+1+m by omega]
    refine (abs_sub_le _ (f (n+1):ℝ) _).trans ((add_le_add (ih (n+1)) (h.gap n).le).trans ?_)
    have h₁ := qpos f n
    have h₂ := qpos f (n+1)
    have h₃ := qpos f (n+1+1)
    field_simp
    linarith only [h₁,h.growth n,h.growth (n+1)]

theorem Chain.realizes : ∃ α : ℝ, tracks α f := by
  have hc : CauchySeq (fun n => (f n:ℝ)) := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨n,hn⟩ := ((h.top.const_div_atTop 2).eventually (gt_mem_nhds he)).exists
    refine ⟨n,?_⟩
    intro m hm
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Real.dist_eq]
    refine (h.distance n m).trans_lt (lt_of_le_of_lt ?_ hn)
    exact div_le_div_of_nonneg_left (by norm_num) (qpos f n)
      (le_mul_of_one_le_right (qpos _ _).le (qone _ _))
  obtain ⟨α,hα⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨α,fun n => ?_⟩
  refine le_of_tendsto ((hα.sub_const (f n:ℝ)).abs) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact h.distance n m

end Examples

end Endpoint

end BeyondBox.Pairs
