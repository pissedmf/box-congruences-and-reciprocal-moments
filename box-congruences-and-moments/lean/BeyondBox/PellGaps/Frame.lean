module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import BeyondBox.PellGaps.Circle

/-!
# Many distinct representations of one difference of squares
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real Filter
open scoped Topology

def logTwo (n : ℕ) := log (log n)

def rate (α c : ℝ) (N : ℕ) : Prop :=
  c * logTwo N / log (logTwo N) ≤ logTwo (multiplicity α N)

/-- A strictly increasing subsequence realizing the indicated limit and the
coefficient log 2 minus a term tending to zero in the multiplicity estimate. -/
def LargeMultiplicity (α T : ℝ) : Prop :=
  ∃ (N : ℕ → ℕ) (c : ℕ → ℝ), StrictMono N ∧ Tendsto N atTop atTop ∧
    Tendsto (fun j ↦ scaled α (N j)) atTop (𝓝 T) ∧
    Tendsto c atTop (𝓝 (log 2)) ∧
    ∀ j, 0 < c j ∧ c j < log 2 ∧ rate α (c j) (N j)

def tolerance (n : ℕ) : ℝ := 1 / ((n : ℝ)+4)

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tolerance_le (n : ℕ) : tolerance n ≤ 1/4 := by
  unfold tolerance
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem tolerance_limit : Tendsto tolerance atTop (𝓝 0) := by
  have hlow (n : ℕ) : (n : ℝ) ≤ n + (4 : ℝ) := by linarith
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)+4) atTop atTop :=
    tendsto_atTop_mono hlow tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop ht

structure Block (q : ℤ) (ρ : ℝ) (M N : ℕ) : Prop where
  valid : 2 ≤ N
  witness : ∃ w ∈ pairs N, denom w = q
  cap : (N : ℝ)^2 ≤ (1+ρ)*q
  count : M ≤ #((pairs N).filter fun w ↦ denom w = q)

theorem Block.lower {q : ℤ} {ρ : ℝ} {M N : ℕ} (B : Block q ρ M N) :
    (q : ℝ) ≤ (N : ℝ)^2 := by
  obtain ⟨w,hw,rfl⟩ := B.witness
  exact_mod_cast (denom_bounds hw).2

theorem small_index {u v q : ℤ} {ρ : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (hv : 0 < v)
    (hq : 4 * u * v = q)
    (hr : 0 < log u - log v ∧ log u - log v ≤ log (1+ρ)) :
    v < u ∧ ((u : ℝ) + v)^2 ≤ (1+ρ)*q := by
  have hu' := Int.cast_pos (R := ℝ) |>.mpr hu
  have hv' := Int.cast_pos (R := ℝ) |>.mpr hv
  have hlt := (log_lt_log_iff hv' hu').mp (sub_pos.mp hr.1)
  have hle : (u : ℝ) ≤ (1+ρ)*v := by
    rw [← log_le_log_iff hu' (by positivity), log_mul (by positivity) hv'.ne']
    linarith [hr.2]
  refine ⟨by exact_mod_cast hlt, ?_⟩
  rw [← hq]
  push_cast
  calc
    _ ≤ (2*(u : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hle hu'.le]

theorem block_of_allocations {ι : Type*} {q : ℤ} {ρ : ℝ} (hρ : 0 < ρ)
    {D : Finset ι} (hD : D.Nonempty) (U V : ι → ℤ)
    (hp : ∀ i ∈ D, 0 < U i ∧ 0 < V i)
    (hq : ∀ i ∈ D, 4 * U i * V i = q)
    (hr : ∀ i ∈ D, 0 < log (U i) - log (V i) ∧ log (U i) - log (V i) ≤ log (1+ρ))
    (hi : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → log (U i) - log (V i) ≠ log (U j) - log (V j)) :
    ∃ N : ℕ, Block q ρ D.card N := by
  obtain ⟨i,hiD,hmax⟩ := D.exists_max_image (fun j ↦ U j + V j) hD
  have hb (j) (hj : j ∈ D) :=
    small_index hρ (hp j hj).1 (hp j hj).2 (hq j hj) (hr j hj)
  let N := (U i + V i).toNat
  have hN : (N : ℤ) = U i + V i := Int.toNat_of_nonneg (add_pos (hp i hiD).1 (hp i hiD).2).le
  have hw (j) (hj : j ∈ D) : (U j - V j,U j + V j) ∈ pairs N ∧
      denom (U j - V j,U j + V j) = q := by
    obtain ⟨hm,he⟩ := pair_factor (hp j hj).2 (hb j hj).1
      (show U j + V j ≤ N by rw [hN]; exact hmax j hj)
    exact ⟨hm,he.trans (hq j hj)⟩
  refine ⟨N, ?_, ⟨_,hw i hiD⟩, ?_, ?_⟩
  · have := hp i hiD
    omega
  · have he : (N : ℝ) = U i + (V i : ℝ) := by exact_mod_cast hN
    rw [he]
    exact (hb i hiD).2
  · refine card_le_card_of_injOn (fun j ↦ (U j - V j,U j + V j))
      (fun j hj ↦ mem_filter.mpr (hw j hj)) ?_
    intro j hj k hk he
    by_contra hne
    have ⟨h₁,h₂⟩ := Prod.mk.inj he
    apply hi _ hj _ hk hne
    rw [show U j = U k by omega, show V j = V k by omega]

end BeyondBox.PellGaps
