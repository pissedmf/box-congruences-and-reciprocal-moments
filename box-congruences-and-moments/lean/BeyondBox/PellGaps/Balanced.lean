module

public import BeyondBox.PellGaps.Distance
public import BeyondBox.PellGaps.Growth

/-!
# The indices whose larger square approaches the Pell denominator
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Filter
open scoped Topology

namespace Quad
variable (Q : Quad)

theorem pellQ_double (P : Orbit) (k : ℕ) : Q.pellQ P k = 2 * Q.A * P.Y (2*k) := by
  rw [pellQ,P.Y_double]
  ring

theorem upperIndex_tendsto (P : Orbit) :
    Tendsto (fun k ↦ (Q.upperIndex P k : ℝ)) atTop atTop := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt P.one_lt_E).atTop_div_const two_pos
  refine tendsto_atTop_mono (fun k ↦ ?_) ht
  rw [div_le_iff₀ two_pos]
  linarith [(Q.index_comparison P k).1]

theorem balanced_at (P : Orbit) (i : ℕ) :
    ∃ k : ℕ, ∃ w : ℤ × ℤ, i ≤ k ∧ Odd k ∧
      (0 < w.1 ∧ w.1 < w.2 ∧ denom w = Q.pellQ P k) ∧
      1 ≤ (w.2 : ℝ)^2 / Q.pellQ P k ∧ (w.2 : ℝ)^2 / Q.pellQ P k ≤ 1 + tolerance i := by
  let F := generalShape Q P
  have hq (k) : F.q k = Q.pellQ P k := by simp [F,generalShape,Shape.q,pellQ]
  obtain ⟨b,hb,hB⟩ := F.blocks (tolerance_pos i)
  obtain ⟨x,⟨N,B⟩,hik⟩ := (hB.and ((stage_tendsto hb.pos).eventually
    (eventually_ge_atTop i))).exists
  obtain ⟨w,hw,he⟩ := B.witness
  obtain ⟨h₁,h₂,h₃⟩ := mem_pairs.mp hw
  have hk := stage_odd hb x
  have hp := Int.cast_pos (R := ℝ) |>.mpr (F.q_pos hk)
  have hL : (F.q (stage b x) : ℝ) ≤ (w.2 : ℝ)^2 := by
    rw [← he,denom]
    push_cast
    linarith [sq_nonneg (w.1 : ℝ)]
  have hU : (w.2 : ℝ)^2 ≤ (N : ℝ)^2 := by
    exact pow_le_pow_left₀ (Int.cast_pos.mpr (h₁.trans h₂)).le (by exact_mod_cast h₃) _
  refine ⟨stage b x,w,hik,hk,⟨h₁,h₂,he.trans (hq _)⟩,?_⟩
  rw [← hq, le_div_iff₀ hp, div_le_iff₀ hp, one_mul]
  exact ⟨hL,hU.trans B.cap⟩

/-- The balanced witnesses use a strictly increasing sequence of Pell exponents. -/
theorem balanced_pell {P : Orbit} (hd : P.d = Q.D) :
    ∃ (k : ℕ → ℕ) (w : ℕ → ℤ × ℤ), StrictMono k ∧
      (∀ j, 0 < (w j).1 ∧ (w j).1 < (w j).2 ∧ denom (w j) = Q.pellQ P (k j) ∧
        near (Q.α * denom (w j)) = (P.E ^ (2*k j))⁻¹) ∧
      Tendsto (fun j ↦ ((w j).2 : ℝ)^2 / Q.pellQ P (k j)) atTop (𝓝 1) := by
  choose k w hk ho hw hl hu using Q.balanced_at P
  obtain ⟨φ,hφ,hkφ⟩ := strictMono_subseq_of_id_le hk
  have ht : Tendsto (fun j ↦ 1 + tolerance j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tolerance_limit
  have hr := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hl hu
  refine ⟨k ∘ φ,w ∘ φ,hkφ,?_,hr.comp hφ.tendsto_atTop⟩
  intro j
  obtain ⟨h₁,h₂,h₃⟩ := hw (φ j)
  exact ⟨h₁,h₂,h₃,by simp only [Function.comp_apply,h₃,Q.pell_distance hd (ho _).pos]⟩

end Quad
end BeyondBox.PellGaps
