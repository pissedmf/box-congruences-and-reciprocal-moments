module

public import BeyondBox.QuotientLift.Base
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable

/-!
# Continuous actions on five distinct roots in a common closure
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Polynomial Finset IntermediateField Filter Topology

/-- A numbering of the geometric roots in the common algebraic closure. -/
structure RootSystem (p : Qbar[X]) where
  r : Fin 5 → Qbar
  injective : Injective r
  prod : p = ∏ i, (X - C (r i))
  roots : ∀ z, p.eval z = 0 ↔ ∃ i, z = r i

namespace RootSystem

theorem exists_of_discr {p : Qbar[X]} (hm : p.Monic) (hn : p.natDegree = 5)
    (hd : p.discr ≠ 0) : Nonempty (RootSystem p) := by
  have hs : p.Separable := by
    apply (isUnit_resultant_iff_isCoprime (g := p.derivative) hm).mp
    have hn' : 0 < p.natDegree := hn.symm ▸ (by decide : 0 < (5:ℕ))
    rw [natDegree_derivative, resultant_deriv (natDegree_pos_iff_degree_pos.mp hn'),
      hm.leadingCoeff,hn]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp))
      one_ne_zero) hd)
  have hq := nodup_roots hs
  have hspl := IsAlgClosed.splits p
  let e : Fin 5 ≃ ↥(p.roots.toFinset) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,Multiset.toFinset_card_of_nodup hq,
      ← hspl.natDegree_eq_card_roots,hn])
  let g : Qbar → Qbar[X] := fun y ↦ X - C y
  refine ⟨⟨fun i ↦ (e i).val,Subtype.val_injective.comp e.injective,?_,?_⟩⟩
  · calc
      _ = (p.roots.map g).prod := hspl.eq_prod_roots_of_monic hm
      _ = ∏ y ∈ p.roots.toFinset, g y := by
        rw [Finset.prod, Multiset.toFinset_val, hq.dedup]
      _ = ∏ y : p.roots.toFinset, g y := (Finset.prod_coe_sort p.roots.toFinset g).symm
      _ = _ := (Fintype.prod_equiv e _ _ (fun _ ↦ rfl)).symm
  · intro z
    have hz : z ∈ p.roots.toFinset ↔ p.eval z = 0 := by
      rw [Multiset.mem_toFinset,mem_roots hm.ne_zero,IsRoot.def]
    rw [← hz]
    constructor
    · intro h
      exact ⟨e.symm ⟨z,h⟩,by rw [e.apply_symm_apply]⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property

lemma eventually_fixed (z : Qbar) : ∀ᶠ σ : ΓQ in 𝓝 1, σ z = z := by
  let E : Inside := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hz : z ∈ E := IntermediateField.subset_adjoin ℚ {z} (Set.mem_singleton _)
  have h := E.fixingSubgroup_isOpen.mem_nhds E.fixingSubgroup.one_mem
  exact Filter.mem_of_superset h fun σ hs ↦
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hs z hz

variable {p : Qbar[X]} (R : RootSystem p) {H : Subgroup ΓQ}

/-- A coefficientwise fixed quintic gives a continuous action of the stabilizer. -/
theorem action (fix : ∀ σ : H, p.map σ.val.toAlgHom.toRingHom = p) :
    ∃ ρ : H →* FivePerm, OpenKernel ρ ∧ ∀ (σ : H) i, σ.val (R.r i) = R.r (ρ σ i) := by
  have h (σ : H) (i : Fin 5) : ∃ j, σ.val (R.r i) = R.r j := by
    apply (R.roots _).mp
    have hi := (R.roots (R.r i)).mpr ⟨i,rfl⟩
    let φ : Qbar →+* Qbar := σ.val.toAlgHom.toRingHom
    change p.eval (φ (R.r i)) = 0
    have he := Polynomial.eval_map_apply (p := p) (f := φ) (R.r i)
    rw [show p.map φ = p from fix σ, hi, map_zero] at he
    exact he
  choose f hf using h
  have hi (σ : H) : Injective (f σ) := by
    intro i j e
    apply R.injective
    apply σ.val.injective
    rw [hf,hf,e]
  let θ (σ : H) : FivePerm := Equiv.ofBijective _ ⟨hi σ,Finite.surjective_of_injective (hi σ)⟩
  have ha (σ : H) (i : Fin 5) : σ.val (R.r i) = R.r (θ σ i) := hf σ i
  have hm (σ τ : H) : θ (σ*τ) = θ σ * θ τ := by
    apply Equiv.ext
    intro i
    apply R.injective
    rw [Perm.mul_apply,← ha,← ha,← ha,Subgroup.coe_mul,AlgEquiv.mul_apply]
  let ρ : H →* FivePerm := MonoidHom.mk' θ hm
  refine ⟨ρ, ?_,ha⟩
  have ht : Tendsto (fun σ : H ↦ σ.val) (𝓝 1) (𝓝 (1 : ΓQ)) :=
    continuous_subtypeVal.tendsto _
  have hh : ∀ᶠ σ : H in 𝓝 1, ∀ i, σ.val (R.r i) = R.r i :=
    eventually_all.mpr (fun i ↦ ht.eventually (eventually_fixed (R.r i)))
  filter_upwards [hh] with σ hs
  apply Equiv.ext
  intro i
  exact R.injective ((ha σ i).symm.trans (hs i))

end RootSystem
end BeyondBox.QuotientLift
