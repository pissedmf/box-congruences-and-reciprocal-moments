module

public import BeyondBox.PellGaps.Allocation
public import BeyondBox.PellGaps.Frame

/-!
# Balanced families from all divisor allocations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real

theorem Seed.block {F : Shape} {A : Seed F} {m L : ℕ} (hm : Odd m) (hL : Odd L)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 3*δ ≤ log (1+ρ))
    (hc : δ ≤ A.center ∧ A.center ≤ 2*δ)
    (hs : 8 * (L.divisors.card : ℝ)^2 * F.P.z (m*A.base) < min δ 1) :
    ∃ N : ℕ, Block (F.q (m*A.base*L)) ρ (2 ^ (L.divisors.card-1)) N := by
  have hh := mul_pos hm.pos A.odd.pos
  have hz := F.P.z_pos (m*A.base)
  have hz' := F.P.z_le hh
  have hD (e : ℕ) (he : e ∈ L.divisors) := Nat.pos_of_mem_divisors he
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  have hn : (L.divisors.erase 1).powerset.Nonempty := ⟨∅,by simp⟩
  rw [← card_erase_of_mem (Nat.one_mem_divisors.mpr hL.pos.ne'), ← card_powerset]
  refine block_of_allocations hρ hn (A.U (m*A.base) L) (A.V (m*A.base) L)
    (fun S _ ↦ A.positive hm hL S) (fun S _ ↦ A.product hm hL S) ?_ ?_
  · intro S hS
    rw [A.ratio hm hL (mem_powerset.mp hS)]
    have hb := abs_le.mp (offset_bound hD hz hz' S)
    constructor <;> linarith [mul_nonneg (sq_nonneg (L.divisors.card : ℝ)) hz.le]
  · intro S hS T hT hne
    have hsS := mem_powerset.mp hS
    have hsT := mem_powerset.mp hT
    rw [A.ratio hm hL hsS, A.ratio hm hL hsT]
    exact fun he ↦ offset_ne hD hz hz' hs₂ (hsS.trans (erase_subset _ _))
      (hsT.trans (erase_subset _ _)) hne (add_left_cancel he)

end BeyondBox.PellGaps
