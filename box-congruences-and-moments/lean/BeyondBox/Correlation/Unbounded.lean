module

public import BeyondBox.Correlation.Excess

/-!
# Unbounded upper limits above the cluster threshold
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

def unbounded (d k : ℕ) (α : ℝ) :=
  ∀ t : ℝ, ∃ᶠ N : ℕ in atTop, t < statistic d k N α

theorem recurs.diverge (h : recurs d α) (hd : 2 ≤ d) (hk : d+1 < k*(d-1)) :
    unbounded d (k+1) α := by
  intro t
  let C := (2:ℝ)^(k+1)*(k+1).factorial
  let b := max 1 t*C
  have hc : 0 < C := by unfold C; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (b^(d-1)*20^(d+1))
  apply frequently_atTop.mpr
  intro N
  obtain ⟨p,L,a,hn,hl,hs,hα⟩ := h.obtain_scale hd (max m (2*(k+1))) N
  refine ⟨_,hn,?_⟩
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hs.pos
  have hl₀ := zero_lt_one.trans_le hl'
  have hm' : b^(d-1)*20^(d+1) < L := hm.trans_le (Nat.cast_le.mpr
    ((le_max_left _ _).trans hl))
  by_contra! ht
  have hw : (L:ℝ)^k ≤ b*p :=
    (hs.many hα ((le_max_right _ _).trans hl)).trans (by
      change _*C ≤ _
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ht.trans (le_max_right _ _)) hc.le) (by positivity))
  have hu := pow_le_pow_left₀ (by positivity) hw (d-1)
  rw [← pow_mul,mul_pow] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left hs.reverse (by positivity))
  rw [mul_pow (20:ℝ),← mul_assoc] at hv
  have hy := hv.trans_lt (mul_lt_mul_of_pos_right hm' (by positivity))
  rw [← pow_succ'] at hy
  exact hy.not_ge (pow_le_pow_right₀ hl' hk)

theorem recurs.higher (h : recurs 2 α) (hk : 5 ≤ k) : unbounded 2 k α := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact h.diverge (by decide) (by simp; omega)

theorem recurs.third (h : recurs d α) (hd : 4 ≤ d) : unbounded d 3 α :=
  h.diverge (k := 2) (by omega) (by omega)

end Correlation

end BeyondBox.Pairs
