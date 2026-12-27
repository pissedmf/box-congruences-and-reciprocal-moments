module

public import BeyondBox.Icosahedron.Sign
public import BeyondBox.Icosahedron.Recognition
public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# The alternating criterion on the actual splitting field of a quintic
-/

@[expose] public section

noncomputable section

open Polynomial Equiv Equiv.Perm
open scoped Classical

namespace BeyondBox.Icosahedron


variable {E : Type*} [Field E] {p : E[X]}

/-- A choice of numbering of the five geometric roots. -/
def numbering (hs : p.Separable) (hd : p.natDegree = 5) :
    Fin 5 ≃ p.rootSet p.SplittingField :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_rootSet_eq_natDegree hs
    (SplittingField.splits p), hd])

def rootAction (e : Fin 5 ≃ p.rootSet p.SplittingField) : p.Gal →* Perm (Fin 5) :=
  e.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom p.Gal _)

theorem rootAction_apply (e : Fin 5 ≃ p.rootSet p.SplittingField) (σ : p.Gal) (i : Fin 5) :
    σ (e i) = (e (rootAction e σ i) : p.SplittingField) := by
  change σ (e i) = (e (e.symm (σ • e i)) : p.SplittingField)
  rw [e.apply_symm_apply]
  rfl

theorem rootAction_injective (e : Fin 5 ≃ p.rootSet p.SplittingField) :
    Function.Injective (rootAction e) := by
  intro σ τ h
  apply Gal.ext
  intro x hx
  obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
  have he : (e i : p.SplittingField) = x := congrArg Subtype.val hi
  rw [← he, rootAction_apply, rootAction_apply, h]

theorem rootAction_prod (e : Fin 5 ≃ p.rootSet p.SplittingField) (hs : p.Separable)
    (hm : p.Monic) :
    p.map (algebraMap E p.SplittingField) = ∏ i, (X - C (e i : p.SplittingField)) := by
  let q := p.map (algebraMap E p.SplittingField)
  let g : p.SplittingField → p.SplittingField[X] := fun y => X - C y
  have hq : q.roots.Nodup := nodup_roots hs.map
  calc
    _ = (q.roots.map g).prod := (SplittingField.splits p).eq_prod_roots_of_monic (hm.map _)
    _ = ∏ y ∈ q.roots.toFinset, g y := by
      rw [Finset.prod, Multiset.toFinset_val, hq.dedup]
    _ = ∏ y : p.rootSet p.SplittingField, g y := (Finset.prod_coe_sort q.roots.toFinset g).symm
    _ = _ := (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm

theorem rootAction_even (e : Fin 5 ≃ p.rootSet p.SplittingField)
    (hs : p.Separable) (hm : p.Monic) (hn : p.natDegree = 5)
    (h2 : (2 : E) ≠ 0) {b : E} (hb : b ≠ 0)
    (hd : (p.map (algebraMap E p.SplittingField)).discr =
      algebraMap E p.SplittingField b ^ 2) :
    (rootAction e).range ≤ alternatingGroup (Fin 5) := by
  rintro _ ⟨σ, rfl⟩
  apply mem_alternatingGroup.mpr
  let j := algebraMap E p.SplittingField
  let s : p.SplittingField →+* p.SplittingField := σ.toAlgHom.toRingHom
  have hh := root_sign (hm.map j) (by rw [natDegree_map, hn])
    (fun i => (e i : p.SplittingField)) (rootAction_prod e hs hm)
    s (rootAction e σ) (rootAction_apply e σ) (α := 1) (b := j b)
    (by rw [one_pow, one_mul]; exact hd) ((map_ne_zero j).mpr hb) (σ.commutes b)
  rcases Int.units_eq_one_or (sign (rootAction e σ)) with h | h
  · exact h
  rw [h, map_one] at hh
  have hv : (1 : p.SplittingField) = -1 := by simpa using hh
  exfalso
  apply (map_ne_zero j).mpr h2
  rw [map_ofNat, ← one_add_one_eq_two]
  exact eq_neg_iff_add_eq_zero.mp hv

theorem rootAction_full (e : Fin 5 ≃ p.rootSet p.SplittingField)
    (he : (rootAction e).range ≤ alternatingGroup (Fin 5)) (hc : 15 ≤ Nat.card p.Gal) :
    (rootAction e).range = alternatingGroup (Fin 5) := by
  let H := (rootAction e).range.subgroupOf (alternatingGroup (Fin 5))
  have hH : 15 ≤ Nat.card H := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe he).toEquiv]
    exact hc.trans (Nat.card_le_card_of_injective (rootAction e).rangeRestrict
      fun _ _ h => rootAction_injective e (congrArg Subtype.val h))
  refine le_antisymm he (Subgroup.subgroupOf_eq_top.mp ?_)
  change H = ⊤
  by_contra hne
  have hi := Nat.mul_le_mul (alternating_index_bound H hne) hH
  rw [H.index_mul_card, nat_card_alternatingGroup, Nat.card_fin] at hi
  exact (by decide : ¬ 5 * 15 ≤ (Nat.factorial 5) / 2) hi

end BeyondBox.Icosahedron
