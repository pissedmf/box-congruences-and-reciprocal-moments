module

public import BeyondBox.PellGaps.Limits
public import BeyondBox.PellGaps.Rate

/-!
# The simultaneous liminf and multiplicity subsequence
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real Filter
open scoped Topology

theorem Model.endpoint (G : Model) :
    spacingLiminf G.Q.α ≤ G.T ∧
    (G.T = (G.Q.m : ℝ) / G.Q.S →
      spacingLiminf G.Q.α = G.T ∧ LargeMultiplicity G.Q.α G.T) := by
  let η (n : ℕ) := 1 - tolerance n
  have hη (n) : 0 < η n := by unfold η; linarith [tolerance_le n]
  have hη' (n) : η n < 1 := sub_lt_self _ (tolerance_pos n)
  choose N hN h₂ hU hR using fun n ↦ G.late (hη n) (hη' n) (tolerance_pos n) (tolerance_le n) n
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hu : Tendsto (fun n ↦ (1 + tolerance n)*G.T) atTop (𝓝 G.T) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tolerance_limit).mul_const G.T
  have hle := liminf_of_seq hn hu hU
  refine ⟨hle,fun he ↦ ⟨le_antisymm hle (he.trans_le (G.Q.lower_liminf false)),?_⟩⟩
  have hl : Tendsto (fun n ↦ G.Q.lowerSeq false (N n)) atTop (𝓝 G.T) := by
    rw [he]
    exact (G.Q.lowerSeq_tendsto false).comp hn
  have hs := tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n ↦ G.Q.lowerSeq_le false (h₂ n)) hU
  have hc : Tendsto (fun n ↦ η n ^ 4 * log 2) atTop (𝓝 (log 2)) := by
    simpa [η] using (((tendsto_const_nhds (x := (1 : ℝ))).sub tolerance_limit).pow 4).mul_const
      (log 2)
  obtain ⟨φ,hφ,hNφ⟩ := strictMono_subseq_of_id_le hN
  refine ⟨N ∘ φ,fun j ↦ η (φ j)^4 * log 2,hNφ,hNφ.tendsto_atTop,
    hs.comp hφ.tendsto_atTop,hc.comp hφ.tendsto_atTop,?_⟩
  intro j
  have hL : 0 < log 2 := log_pos (by norm_num)
  have hp := hη (φ j)
  refine ⟨by positivity,?_,hR (φ j) he⟩
  exact mul_lt_of_lt_one_left hL (pow_lt_one₀ hp.le (hη' _) (by decide : 4 ≠ (0 : ℕ)))

namespace Quad
variable (Q : Quad)

/-- Theorem 1, with the stronger restricted minimum in the lower bound. -/
theorem circle :
    (Q.minimum true : ℝ) / Q.S ≤ spacingLiminf Q.α ∧
    spacingLiminf Q.α ≤ (Q.A : ℝ) / Q.S ∧
    (Q.m = Q.A → spacingLiminf Q.α = (Q.A : ℝ) / Q.S ∧
      LargeMultiplicity Q.α ((Q.A : ℝ) / Q.S)) := by
  obtain ⟨P,hd⟩ := Q.exists_orbit
  obtain ⟨hu,he⟩ := (generalModel Q hd).endpoint
  refine ⟨Q.lower_liminf true,hu,fun hm ↦ he ?_⟩
  change (Q.A : ℝ) / Q.S = (Q.m : ℝ) / Q.S
  rw [hm]

theorem monic (h : Q.A = 1) :
    spacingLiminf Q.α = 1 / Q.S ∧ LargeMultiplicity Q.α (1 / Q.S) := by
  simpa only [h,Int.cast_one] using Q.circle.2.2 (Q.m_eq_of_monic h)

end Quad
end BeyondBox.PellGaps
