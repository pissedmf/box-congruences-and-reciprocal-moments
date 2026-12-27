module

public import BeyondBox.NewPoints.Index

/-!
# Symmetric, cyclic cubic and regular actions
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm
open scoped Classical

namespace BeyondBox.NewPoints

section Symmetric

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def subgroupIndex (H : Subgroup (Perm Ω)) (τ : H) := permIndex (τ : Perm Ω)

theorem subgroupIndex_pos (H : Subgroup (Perm Ω)) (τ : H) (h : τ ≠ 1) :
    0 < subgroupIndex H τ :=
  permIndex_pos (fun he => h (Subtype.ext he))

/-- The group-specific estimate is never worse than the symmetric-group one. -/
theorem b_subgroup_le (H : Subgroup (Perm Ω)) [Nontrivial H] :
    b (subgroupIndex H) ≤ 1 / 2 := by
  obtain ⟨τ, hτ, he⟩ := b_attained (subgroupIndex H)
  rw [← he, costRatio, ← Subgroup.orderOf_coe τ]
  exact (div_le_iff₀ (by exact_mod_cast subgroupIndex_pos H τ hτ :
    (0 : ℝ) < subgroupIndex H τ)).mpr (perm_cost_le _)

/-- A transposition attains the universal upper bound. -/
theorem b_symmetric (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω] :
    b (permIndex : Perm Ω → ℕ) = 1 / 2 := by
  apply le_antisymm
  · obtain ⟨τ, hτ, he⟩ := b_attained (permIndex : Perm Ω → ℕ)
    rw [← he, costRatio]
    exact (div_le_iff₀ (by exact_mod_cast permIndex_pos hτ :
      (0 : ℝ) < permIndex τ)).mpr (perm_cost_le _)
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Ω
  have hs : (swap x y).IsSwap := ⟨x,y,hxy,rfl⟩
  have hn : swap x y ≠ 1 := by
    intro he
    have ho := hs.orderOf
    simp [he] at ho
  apply le_trans _ (le_b permIndex hn)
  norm_num [costRatio, hs.orderOf, permIndex, isSwap_iff_cycleType.mp hs]

theorem b_alternating_three :
    b (subgroupIndex (alternatingGroup (Fin 3))) = 1 / 3 := by
  obtain ⟨τ,hτ,he⟩ := b_attained (subgroupIndex (alternatingGroup (Fin 3)))
  have hd : orderOf τ ∣ 3 := by
    have h := orderOf_dvd_card (x := τ)
    rwa [card_alternatingGroup, Fintype.card_fin, show Nat.factorial 3 / 2 = 3 by decide] at h
  have ho : orderOf τ = 3 :=
    ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ hd).resolve_left
      (fun h => hτ (orderOf_eq_one_iff.mp h))
  have hp : orderOf (τ : Perm (Fin 3)) = 3 := (Subgroup.orderOf_coe τ).trans ho
  have hc : IsCycle (τ : Perm (Fin 3)) :=
    isCycle_of_prime_order' (by rw [hp]; decide) (by rw [hp, Fintype.card_fin]; decide)
  rw [← he, costRatio, ho, subgroupIndex, permIndex, hc.cycleType, ← hc.orderOf, hp]
  norm_num

end Symmetric

section Regular

variable {G : Type} [Group G] [Fintype G]

/-- In the left regular action every cycle has the order of the element. -/
theorem regular_cycle_length {τ : G} {k : ℕ}
    (hk : k ∈ (MulAction.toPermHom G G τ).cycleType) : k = orderOf τ := by
  let ρ := MulAction.toPermHom G G
  have ho : orderOf (ρ τ) = orderOf τ := orderOf_injective ρ MulAction.toPerm_injective τ
  apply Nat.dvd_antisymm ((dvd_of_mem_cycleType hk).trans (dvd_of_eq ho))
  rw [cycleType_def, Multiset.mem_map] at hk
  obtain ⟨c,hc,rfl⟩ := hk
  have hmem : c ∈ (ρ τ).cycleFactorsFinset := hc
  have hcyc := (mem_cycleFactorsFinset_iff.mp hmem).1
  obtain ⟨x,hx⟩ := hcyc.nonempty_supportFinset
  change orderOf τ ∣ c.supportFinset.card
  rw [← hcyc.orderOf]
  apply orderOf_dvd_of_pow_eq_one
  suffices τ ^ orderOf c * x = 1 * x from mul_right_cancel this
  rw [one_mul]
  change ρ (τ ^ orderOf c) x = x
  rw [map_pow, ← cycleOf_pow_apply_self, ← cycle_is_cycleOf hx hmem, pow_orderOf_eq_one,
    one_apply]

theorem regular_cycle_count {τ : G} (ht : τ ≠ 1) :
    (MulAction.toPermHom G G τ).cycleType.card * orderOf τ = Fintype.card G := by
  let σ := MulAction.toPermHom G G τ
  have hu : σ.supportFinset = univ := by
    apply eq_univ_of_forall
    intro x
    rw [mem_supportFinset_iff]
    change τ * x ≠ x
    exact fun he => ht (mul_right_cancel (he.trans (one_mul x).symm))
  have hc : σ.cycleType = Multiset.replicate σ.cycleType.card (orderOf τ) :=
    Multiset.eq_replicate.mpr ⟨rfl, fun _ hk => regular_cycle_length hk⟩
  have hs := σ.sum_cycleType
  rw [hu, card_univ, hc, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hs
  exact hs

def regularIndex (τ : G) := permIndex (MulAction.toPermHom G G τ)

theorem regularIndex_pos (τ : G) (ht : τ ≠ 1) : 0 < regularIndex τ := by
  apply permIndex_pos
  intro he
  apply ht
  apply MulAction.toPerm_injective (β := G)
  exact he.trans (map_one (MulAction.toPermHom G G)).symm

theorem regularIndex_identity {τ : G} (ht : τ ≠ 1) :
    (regularIndex τ : ℝ) * orderOf τ = (Fintype.card G : ℝ) * ((orderOf τ : ℝ) - 1) := by
  let σ := MulAction.toPermHom G G τ
  have hc : σ.cycleType.card * orderOf τ = Fintype.card G := regular_cycle_count ht
  have hu : σ.supportFinset = univ := by
    apply eq_univ_of_forall
    intro x
    rw [mem_supportFinset_iff]
    change τ * x ≠ x
    exact fun he => ht (mul_right_cancel (he.trans (one_mul x).symm))
  have hle : σ.cycleType.card ≤ σ.cycleType.sum :=
    (card_le_permIndex σ).trans (Nat.sub_le _ _)
  change ((σ.cycleType.sum - σ.cycleType.card : ℕ) : ℝ) * _ = _
  rw [Nat.cast_sub hle, σ.sum_cycleType, hu, card_univ, sub_mul,
    ← Nat.cast_mul σ.cycleType.card, hc]
  ring

/-- The ratio is independent of the order of the nonidentity element. -/
theorem b_regular (G : Type) [Group G] [Fintype G] [Nontrivial G] :
    b (regularIndex : G → ℕ) = 1 / (Fintype.card G : ℝ) := by
  obtain ⟨τ,hτ,he⟩ := b_attained (regularIndex : G → ℕ)
  rw [← he, costRatio]
  have hi : 0 < (regularIndex τ : ℝ) := by exact_mod_cast regularIndex_pos τ hτ
  have ho : 0 < (orderOf τ : ℝ) := by exact_mod_cast orderOf_pos τ
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  linarith [regularIndex_identity hτ]

end Regular
end BeyondBox.NewPoints
