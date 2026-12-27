module

public import BeyondBox.SquareSieve.Index
public import BeyondBox.FieldProducts.Independent
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Data.ZMod.Basic

/-!
# The quintic stabilizer and quadratic base change
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Function MulAction

variable {Γ : Type*} [Group Γ]

/-- On the Galois group, the quintic subfield corresponds to the inverse
image of a point stabilizer. -/
def quintic (ρ : Γ →* A5) : Subgroup Γ :=
  (stabilizer A5 (0 : Fin 5)).comap ρ

theorem stabilizer_index : (stabilizer A5 (0 : Fin 5)).index = 5 := by
  let : IsPretransitive A5 (Fin 5) :=
    alternatingGroup.isPretransitive_of_three_le_card (Fin 5) (by simp)
  rw [index_stabilizer_of_transitive, Nat.card_fin]

theorem quintic_index {ρ : Γ →* A5} (hρ : Surjective ρ) : (quintic ρ).index = 5 := by
  rw [quintic, Subgroup.index_comap_of_surjective _ hρ, stabilizer_index]

theorem quintic_core {ρ : Γ →* A5} (hρ : Surjective ρ) :
    (quintic ρ).normalCore = ρ.ker := by
  apply le_antisymm
  · let N := (quintic ρ).normalCore
    have hN : N ≤ quintic ρ := Subgroup.normalCore_le _
    have hmap : N.map ρ ≤ stabilizer A5 (0 : Fin 5) := Subgroup.map_le_iff_le_comap.mpr hN
    have : (N.map ρ).Normal := Subgroup.Normal.map inferInstance ρ hρ
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (N := N.map ρ) (by simp) with h | h
    · exact (Subgroup.map_eq_bot_iff N).mp h
    · rw [h] at hmap
      have hidx := stabilizer_index
      rw [top_unique hmap, Subgroup.index_top] at hidx
      omega
  · apply Subgroup.normal_le_normalCore.mpr
    intro x hx
    change ρ x ∈ stabilizer A5 (0 : Fin 5)
    rw [MonoidHom.mem_ker.mp hx]
    exact Subgroup.one_mem _

abbrev C2 := Multiplicative (ZMod 2)

theorem binary_card : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (ZMod 2) = 2
  exact ZMod.card _

theorem binary_square (x : C2) : x ^ 2 = 1 := by
  simpa only [binary_card] using (pow_card_eq_one' (x := x))

theorem onto_index {B : Type*} [Group B] {f : Γ →* B} (hf : Surjective f) :
    f.ker.index = Nat.card B := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top]

/-- Disjointness and the full direct product, via simplicity of A₅. -/
theorem pair_onto {ρ : Γ →* A5} {χ : Γ →* C2} (hρ : Surjective ρ)
    (hχ : Surjective χ) : Surjective (ρ.prod χ) := by
  rintro ⟨a,b⟩
  obtain ⟨γ, hγ⟩ := hχ b
  obtain ⟨δ, hδ, hρδ⟩ := FieldProducts.independent_A5
    (fun _ : Unit => ρ) (fun _ => hρ) (fun i j h => (h (Subsingleton.elim i j)).elim)
    χ (fun _ => a * (ρ γ)⁻¹)
  use δ * γ
  change (ρ (δ * γ), χ (δ * γ)) = (a,b)
  rw [map_mul, map_mul, hδ, one_mul, hγ, hρδ (), inv_mul_cancel_right]

theorem onto_relative {ρ : Γ →* A5} {χ : Γ →* C2}
    (h : Surjective (ρ.prod χ)) : Surjective (ρ.comp χ.ker.subtype) := by
  intro a
  obtain ⟨γ,hγ⟩ := h (a,1)
  change (ρ γ,χ γ) = (a,1) at hγ
  obtain ⟨hρ,hχ⟩ := Prod.mk.inj hγ
  exact ⟨⟨γ,MonoidHom.mem_ker.mpr hχ⟩,hρ⟩

end BeyondBox.SquareSieve
