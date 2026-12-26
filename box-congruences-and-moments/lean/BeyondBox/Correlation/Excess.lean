module

public import BeyondBox.Correlation.Cluster

/-!
# Fourth-order and higher-degree failures at the critical exponents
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

theorem recurs.obtain_scale (h : recurs d α) (hd : 2 ≤ d) (m N : ℕ) :
    ∃ p L a, N ≤ L*p ∧ m ≤ L ∧ Scale d p L ∧ α ∈ interval (p^d) a := by
  obtain ⟨p,hp,⟨a,ha⟩,L,hl,hs⟩ := frequently_atTop.mp
    (h.and_eventually (scales hd m)) N
  exact ⟨p,L,a,hp.trans (Nat.le_mul_of_pos_left _ hs.pos),hl,hs,ha⟩

def excess (d k : ℕ) (α : ℝ) :=
  ∃ c : ℝ, poisson k < c ∧ ∃ᶠ N : ℕ in atTop, c ≤ statistic d (k+1) N α

theorem excess.failure (h : excess d k α) :
    ¬ Tendsto (fun N => statistic d (k+1) N α) atTop (𝓝 (poisson k)) := by
  obtain ⟨c,hc,hf⟩ := h
  intro ht
  exact hf (ht.eventually (gt_mem_nhds hc) |>.mono fun _ h => not_le.mpr h)

theorem recurs.fourth (h : recurs 2 α) : excess 2 3 α := by
  refine ⟨1/3200000,(comparison 3).trans_lt (by norm_num [radius]),frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨p,L,a,hn,hl,hs,hα⟩ := h.obtain_scale (by decide) 8 N
  refine ⟨_,hn,?_⟩
  have he := hs.many hα (k := 3) hl
  have hr := hs.reverse
  norm_num [Nat.factorial] at he hr
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hs.primeSize : (0:ℝ) < p)
  linarith

theorem recurs.cubic (h : recurs 3 α) : excess 3 2 α := by
  refine ⟨1/20000,(comparison 2).trans_lt (by norm_num [radius]),frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨p,L,a,hn,hl,hs,hα⟩ := h.obtain_scale (by decide) 6 N
  refine ⟨_,hn,?_⟩
  have he := hs.many hα (k := 2) hl
  have hr := hs.reverse
  norm_num [Nat.factorial] at he hr
  have ht : (p:ℝ) ≤ (20*L:ℝ)^2 :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (by linarith)
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hs.primeSize : (0:ℝ) < p)
  linarith

end Correlation

end BeyondBox.Pairs
