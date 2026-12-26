module

public import BeyondBox.Correlation.Statistic

/-!
# Choosing an integer scale for clusters of any degree
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

structure Scale (d p L : ℕ) : Prop where
  base : 2 ≤ d
  pos : 0 < L
  primeSize : 0 < p
  lower : (10*L)^(d+1) ≤ p^(d-1)
  upper : p^(d-1) ≤ (20*L)^(d+1)

theorem scales (hd : 2 ≤ d) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∃ L, m ≤ L ∧ Scale d p L := by
  let M := m+1
  filter_upwards [eventually_ge_atTop ((10*M)^(d+1)),eventually_ge_atTop (1:ℕ)]
    with p hp hp'
  let P := fun i : ℕ => (10*i)^(d+1) ≤ p^(d-1)
  have hM : M ≤ p := le_trans (show M ≤ 10*M by omega)
    ((Nat.le_self_pow (by omega : d+1 ≠ 0) _).trans hp)
  have hv : P M := hp.trans (Nat.le_self_pow (by omega : d-1 ≠ 0) p)
  let L := Nat.findGreatest P p
  have hl : M ≤ L := Nat.le_findGreatest hM hv
  have ht : P L := Nat.findGreatest_spec hM hv
  have hr : L < p := by
    by_contra! he
    have h₁ := Nat.pow_lt_pow_left (show p < 10*L by omega) (by omega : d+1 ≠ 0)
    have h₂ := Nat.pow_le_pow_right hp' (by omega : d-1 ≤ d+1)
    exact h₁.not_ge (le_trans ht h₂)
  refine ⟨L,by omega,hd,by omega,hp',ht,?_⟩
  have hh : ¬ P (L+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self L) hr
  exact (le_of_not_ge hh).trans (Nat.pow_le_pow_left (by omega) _)

namespace Scale
variable (h : Scale d p L)
include h

theorem strong : (10:ℝ)^3*(L*p:ℝ)^(d+1) ≤ ((p:ℝ)^d)^2 := by
  have hl : ((10:ℝ)*L)^(d+1) ≤ (p:ℝ)^(d-1) := by exact_mod_cast h.lower
  have hd := h.base
  calc
    _ ≤ (10:ℝ)^(d+1)*(L*p:ℝ)^(d+1) := by gcongr; norm_num; omega
    _ = (10*L:ℝ)^(d+1)*(p:ℝ)^(d+1) := by rw [mul_pow,mul_pow]; ring
    _ ≤ (p:ℝ)^(d-1)*(p:ℝ)^(d+1) := by gcongr
    _ = _ := by rw [← pow_add,← pow_mul,show d-1+(d+1) = d*2 by omega]

theorem reverse : (p:ℝ)^(d-1) ≤ (20*L:ℝ)^(d+1) := by exact_mod_cast h.upper

end Scale

end Correlation

end BeyondBox.Pairs
