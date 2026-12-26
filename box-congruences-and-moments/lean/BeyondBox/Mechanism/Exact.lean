module

public import BeyondBox.Mechanism.Blocks

/-!
# Exact dimension of the quadruple mechanism, with or without the pair laws
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Multiplicity

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

open Spectrum Correlation

variable {d e w g q v G : ℕ} {B A : ℝ}

def mechanism := {x : ℝ | ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ, 0 < c ∧ x ∈ frequent B c}

theorem upper : dimH mechanism ≤ 3/4 := by
  have he : mechanism ⊆ ⋃ (j : ℕ) (k : ℕ), frequent (j+1) (tolerance k) := by
    rintro x ⟨B,hb,c,hc,hx,h⟩
    obtain ⟨j,hj⟩ := exists_nat_gt B
    obtain ⟨k,hk⟩ := (tolerance_small.eventually (ge_mem_nhds hc)).exists
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨k,hx,h.mono ?_⟩⟩
    rintro N ⟨q,hq,hh,z,hz⟩
    exact ⟨q,hq,(mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans hh,z,
      hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  refine (dimH_mono he).trans ?_
  simp only [dimH_iUnion]
  refine iSup_le fun j => iSup_le fun k => ?_
  have hd : ENNReal.ofReal (3/4) = 3/4 := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [← hd]
  exact Cantor.dim_upper fun _ hs => frequent_null (tolerance_pos k) (by positivity) hs

theorem recurring {z : ℤ} (hs : Correlation.Scale 2 g n) (hn : 8 ≤ n) (hx : x ∈ Correlation.interval (g^2) z) :
    Witness x 3 (1/(8^4*20^3)) (n*g) := by
  have hg := hs.primeSize
  have hl := hs.pos
  refine ⟨g^2,by positivity,?_,z,?_⟩
  · let m := n/4
    have ht : n ≤ 8*m := by unfold m; omega
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n)
      (by exact_mod_cast ht : (n:ℝ) ≤ 8*m) 4
    have hv := hs.reverse
    norm_num at hv
    rw [Nat.cast_mul]
    refine le_trans ?_ (many_four hg (show 4*m ≤ n by unfold m; omega))
    linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) n)]
  have ht := hs.strong
  norm_num at ht
  have h₀ : (0:ℝ) ≤ 2/((g^2:ℕ):ℝ)^2 := by positivity
  rw [abs_of_nonneg (by linarith [hx.1])]
  refine le_trans (show x-z/((g^2:ℕ):ℝ) ≤ 3/((g^2:ℕ):ℝ)^2 by linarith [hx.2]) ?_
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  push_cast
  nlinarith [show 0 ≤ ((n:ℝ)*g)^3 by positivity]

theorem contains (h : x ∈ Cantor.coefficients 2) : x ∈ mechanism := by
  refine ⟨3,by norm_num,1/(8^4*20^3),by positivity,Set.Ioo_subset_Icc_self h.1,
    frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨p,L,a,hn,hl,hs,hx⟩ := h.2.2.obtain_scale (by decide) 8 N
  exact ⟨_,hn,recurring hs hl hx⟩

theorem dimension : dimH mechanism = 3/4 := by
  refine le_antisymm upper ?_
  rw [← Cantor.three_quarters]
  exact dimH_mono fun _ h => contains h

theorem with_pair_laws :
    dimH {x ∈ mechanism | Cantor.Regular x ∧ Ordinary x ∧
      ∀ t : ℝ, 0 < t → t < 6/5 → Centered x t} = 3/4 := by
  refine le_antisymm ((dimH_mono (Set.sep_subset ..)).trans upper) ?_
  rw [← simultaneous_dim]
  exact dimH_mono fun _ h => ⟨contains h.1,h.1.2.1,h.2.1,
    fun t ht hu => (h.2.2.1 t ht hu).center⟩

end Multiplicity

end BeyondBox.Pairs
