module

public import BeyondBox.DoublePell.Construction
public import BeyondBox.DoublePell.Scale

/-!
# All-scale bounds for every irrational element of a real quadratic field
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d : ℕ} {α : ℝ}

/-- Finite initial scales can be included without changing the exponent. -/
theorem extend_gap {N₀ : ℕ} {F : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hF : ∀ N, 2 ≤ N → 1 ≤ F N)
    (h : ∀ N, N₀ ≤ N → δ α N ≤ C * F N / N) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N → δ α N ≤ B * F N / N := by
  let D := ∑ i ∈ range N₀, (i : ℝ) * δ α i
  have hn : ∀ i ∈ range N₀, 0 ≤ (i : ℝ) * δ α i :=
    fun i _ => mul_nonneg (Nat.cast_nonneg i) (δ_nonneg _ _)
  have hD : 0 ≤ D := sum_nonneg hn
  refine ⟨C+D, by positivity, ?_⟩
  intro N hN
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hF' := hF N hN
  rcases le_or_gt N₀ N with hle | hlt
  · exact (h N hle).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by linarith)) hp.le)
  · apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have ht : (N : ℝ)*δ α N ≤ D := single_le_sum hn (mem_range.mpr hlt)
    exact ht.trans ((le_add_of_nonneg_left hC.le).trans
      (le_mul_of_one_le_right (by positivity) hF'))

/-- The upper estimate with an explicit quantifier at every rank. -/
theorem billiard_upper (hd : 0 < d) (hs : ¬ IsSquare d) (hα : 0 < α)
    (hi : Irrational α) (hf : InField d α) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      δ α N ≤ B * Real.exp (C * Real.sqrt (Real.log N)) / N := by
  obtain ⟨A,a,_,ha,ha'⟩ := hf.large hα
  obtain ⟨K,_,hg⟩ := paired_gap hα hi
  obtain ⟨z,hz⟩ := choose_unit hd hs A K ha'
  obtain ⟨N₀,hN₀⟩ := all_scales hz.gt
  let C := 900 * Real.sqrt (Real.log (posEmb z))
  let F := fun N : ℕ => Real.exp (C * Real.sqrt (Real.log N))
  have hc : 0 < C := by
    unfold C
    exact mul_pos (by norm_num) (Real.sqrt_pos_of_pos (Real.log_pos hz.gt))
  have hF : ∀ N : ℕ, 2 ≤ N → 1 ≤ F N := by
    intro N _
    exact Real.one_le_exp (mul_nonneg hc.le (Real.sqrt_nonneg _))
  have h : ∀ N : ℕ, N₀ ≤ N → δ α N ≤ 1 * F N / N := by
    intro N hN
    obtain ⟨h,l,m,hb,he,hm,hp,hu⟩ := hN₀ N hN
    rw [one_mul]
    exact (hz.gap hd hs ha hg hm hb he hp).trans hu
  obtain ⟨B,hB,h'⟩ := extend_gap zero_lt_one hF h
  exact ⟨B,C,hB,hc,h'⟩

/-- Both inequalities of the general rectangular billiard theorem. -/
theorem billiard_general (hd : 0 < d) (hs : ¬ IsSquare d) (hα : 0 < α)
    (hi : Irrational α) (hf : InField d α) :
    ∃ c B C : ℝ, 0 < c ∧ 0 < B ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      c / N ≤ δ α N ∧ δ α N ≤ B * Real.exp (C * Real.sqrt (Real.log N)) / N := by
  obtain ⟨c,hc,hl⟩ := billiard_lower hs hα hi hf
  obtain ⟨B,C,hB,hC,hu⟩ := billiard_upper hd hs hα hi hf
  exact ⟨c,B,C,hc,hB,hC,fun N hN => ⟨hl N hN,hu N hN⟩⟩

end BeyondBox.DoublePell
