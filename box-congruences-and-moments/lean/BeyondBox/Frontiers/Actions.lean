module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Burnside bounds for the actual finite action
-/

@[expose] public section

noncomputable section

open Finset MulAction
open scoped Classical

namespace BeyondBox.Frontiers

variable (G T : Type*) [Group G] [Fintype T] [MulAction G T]

/-- The quotient by the orbit relation, including non-free orbits. -/
abbrev Orbits := orbitRel.Quotient G T

def J := Fintype.card (Orbits G T)

/-- The set of parameters with some nonidentity symmetry fixing them. -/
def bad := (univ : Finset T).filter fun t => ∃ g : G, g ≠ 1 ∧ g • t = t

def B := (bad G T).card

theorem bad_iff (t : T) : t ∈ bad G T ↔ stabilizer G t ≠ ⊥ := by
  simp only [bad,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨g,hg,he⟩ h
    have hm : g ∈ stabilizer G t := he
    rw [h,Subgroup.mem_bot] at hm
    exact hg hm
  intro h
  by_contra hn
  apply h
  refine bot_unique fun g hg => Subgroup.mem_bot.mpr (Classical.byContradiction fun hne => ?_)
  exact hn ⟨g,hne,hg⟩

theorem J_pos [Nonempty T] : 0 < J G T :=
  Fintype.card_pos_iff.mpr ⟨Quotient.mk _ (Classical.arbitrary T)⟩

theorem fixed_one : Fintype.card (fixedBy T (1:G)) = Fintype.card T := by
  apply Fintype.card_congr
  exact ⟨Subtype.val,fun t => ⟨t,one_smul G t⟩,fun _ => rfl,fun _ => rfl⟩

theorem fixed_le_bad (g : G) (hg : g ≠ 1) : Fintype.card (fixedBy T g) ≤ B G T := by
  let ϕ : fixedBy T g → ↥(bad G T) := fun x =>
    ⟨x.val,mem_filter.mpr ⟨mem_univ _,g,hg,x.property⟩⟩
  have hi : Function.Injective ϕ := fun _ _ h => Subtype.ext (congrArg (fun z : ↥(bad G T) => z.val) h)
  exact (Fintype.card_le_of_injective ϕ hi).trans_eq (Fintype.card_coe _)

variable [Fintype G]

/-- Burnside with the identity separated. No hypothesis on the non-free locus is needed. -/
theorem burnside_remainder :
    J G T * Fintype.card G =
      Fintype.card T + ∑ g ∈ (univ : Finset G).erase 1, Fintype.card (fixedBy T g) := by
  rw [J,← sum_card_fixedBy_eq_card_orbits_mul_card_group G T,
    ← sum_erase_add _ _ (mem_univ (1:G)),fixed_one,add_comm]

theorem burnside_bounds :
    Fintype.card T ≤ J G T * Fintype.card G ∧
    J G T * Fintype.card G ≤ Fintype.card T + (Fintype.card G - 1) * B G T := by
  rw [burnside_remainder]
  refine ⟨Nat.le_add_right ..,Nat.add_le_add_left ?_ _⟩
  refine (sum_le_sum (fun g hg => fixed_le_bad G T g (mem_erase.mp hg).1)).trans ?_
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul]

theorem free_quotient_bounds :
    0 ≤ (J G T : ℝ) - (Fintype.card T : ℝ) / Fintype.card G ∧
    (J G T : ℝ) - (Fintype.card T : ℝ) / Fintype.card G ≤ B G T := by
  have hg : 0 < (Fintype.card G:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  obtain ⟨hl,hu⟩ := burnside_bounds G T
  have hh : J G T * Fintype.card G ≤ Fintype.card T + Fintype.card G * B G T :=
    hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
  rw [sub_nonneg,div_le_iff₀ hg,sub_le_comm,le_div_iff₀ hg]
  refine ⟨by exact_mod_cast hl,?_⟩
  have h : (J G T:ℝ)*Fintype.card G ≤ Fintype.card T + (Fintype.card G:ℝ)*B G T := by
    exact_mod_cast hh
  linarith

end BeyondBox.Frontiers
