module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.IndexNormal

/-!
# Recognizing the degree-five group from its Frobenius orders
-/

@[expose] public section

noncomputable section

open Equiv Equiv.Perm
open scoped Classical

namespace BeyondBox.Icosahedron


/-- Every proper subgroup of A₅ has index at least five. The proof uses the
faithful action on cosets furnished by simplicity. -/
theorem alternating_index_bound (S : Subgroup (alternatingGroup (Fin 5))) (hS : S ≠ ⊤) :
    5 ≤ S.index := by
  have hcore : S.normalCore = ⊥ := by
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top
      (N := S.normalCore) (by simp) with h | h
    · exact h
    · exact (hS (top_unique (by rw [← h]; exact S.normalCore_le))).elim
  have hd := S.index_normalCore_le_factorial_index
  rw [hcore, Subgroup.index_bot, nat_card_alternatingGroup, Nat.card_fin] at hd
  by_contra! h
  have : (Nat.factorial 5) / 2 ≤ (Nat.factorial 4) := hd.trans (Nat.factorial_le (by omega))
  exact (by decide : ¬ (Nat.factorial 5) / 2 ≤ (Nat.factorial 4)) this

theorem alternating_eq_top_of_dvd (S : Subgroup (alternatingGroup (Fin 5)))
    (h3 : 3 ∣ Nat.card S) (h5 : 5 ∣ Nat.card S) : S = ⊤ := by
  have hc : 15 ≤ Nat.card S :=
    Nat.le_of_dvd Nat.card_pos ((show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3 h5)
  by_contra h
  have hx := Nat.mul_le_mul (alternating_index_bound S h) hc
  rw [S.index_mul_card, nat_card_alternatingGroup, Nat.card_fin] at hx
  exact (by decide : ¬ 5 * 15 ≤ (Nat.factorial 5) / 2) hx

theorem eq_alternatingGroup_of_dvd (H : Subgroup (Perm (Fin 5)))
    (hH : H ≤ alternatingGroup (Fin 5)) (h3 : 3 ∣ Nat.card H) (h5 : 5 ∣ Nat.card H) :
    H = alternatingGroup (Fin 5) := by
  have he := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv
  exact le_antisymm hH (Subgroup.subgroupOf_eq_top.mp
    (alternating_eq_top_of_dvd _ (he.symm ▸ h3) (he.symm ▸ h5)))

private theorem odd_mem_alternating {σ : Perm (Fin 5)} (h : Odd (orderOf σ)) :
    σ ∈ alternatingGroup (Fin 5) := by
  obtain ⟨k, hk⟩ := h
  have e : sign σ ^ orderOf σ = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rw [hk, pow_succ, pow_mul, sq, Int.units_mul_self, one_pow, one_mul] at e
  exact mem_alternatingGroup.mpr e

/-- The two Frobenius orders suffice even if the sign character is nontrivial. -/
theorem alternatingGroup_le_of_orders (H : Subgroup (Perm (Fin 5)))
    (h3 : ∃ x ∈ H, orderOf x = 3) (h5 : ∃ x ∈ H, orderOf x = 5) :
    alternatingGroup (Fin 5) ≤ H := by
  let K := H ⊓ alternatingGroup (Fin 5)
  have hodd : ∀ (n : ℕ), Odd n → (∃ x ∈ H, orderOf x = n) → n ∣ Nat.card K := by
    rintro n hn ⟨x, hx, rfl⟩
    have hxK : x ∈ K := ⟨hx, odd_mem_alternating hn⟩
    simpa only [Subgroup.orderOf_mk] using orderOf_dvd_natCard (⟨x, hxK⟩ : K)
  have e := eq_alternatingGroup_of_dvd K inf_le_right
    (hodd 3 (by decide) h3) (hodd 5 (by decide) h5)
  exact e.ge.trans inf_le_left

theorem eq_top_of_orders_of_odd (H : Subgroup (Perm (Fin 5)))
    (h3 : ∃ x ∈ H, orderOf x = 3) (h5 : ∃ x ∈ H, orderOf x = 5)
    (hodd : ∃ y ∈ H, sign y = -1) : H = ⊤ := by
  have hle := alternatingGroup_le_of_orders H h3 h5
  obtain ⟨y, hy, hsy⟩ := hodd
  apply top_unique
  intro x _
  rcases Int.units_eq_one_or (sign x) with e | e
  · exact hle (mem_alternatingGroup.mpr e)
  · have hxy : x * y ∈ H := hle (mem_alternatingGroup.mpr (by
      rw [map_mul, e, hsy, neg_mul_neg, one_mul]))
    simpa using H.mul_mem hxy (H.inv_mem hy)

end BeyondBox.Icosahedron
