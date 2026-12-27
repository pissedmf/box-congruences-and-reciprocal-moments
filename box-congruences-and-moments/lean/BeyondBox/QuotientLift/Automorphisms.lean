module

public import BeyondBox.QuotientLift.Coordinates

/-!
# Automorphisms of the degree-five alternating group
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Equiv.Perm
open scoped Pointwise

/- The five Sylow 2-subgroups of A₅, indexed by their unique fixed points. -/
namespace Five

def V (i : Fin 5) : Subgroup A5 :=
  let s : Finset (Fin 5) := {i}ᶜ
  (alternatingGroup.kleinFour s).map (alternatingGroup.ofSubtype s)

lemma card_V (i : Fin 5) : Nat.card (V i) = 4 := by
  unfold V
  dsimp only
  rw [Subgroup.card_map_of_injective alternatingGroup.ofSubtype_injective,
    alternatingGroup.kleinFour_card_of_card_eq_four (by simp)]

lemma mem_V (i : Fin 5) (x : A5) : x ∈ V i ↔
    (x : FivePerm) i = i ∧ (x = 1 ∨ (x : FivePerm).cycleType = {2,2}) := by
  have h := alternatingGroup.mem_map_kleinFour_ofSubtype
    (s := ({i}ᶜ : Finset (Fin 5))) (by simp [Finset.card_compl]) x
  simpa only [Finset.subset_compl_singleton, mem_supportFinset_iff,
    not_not, show ((x : FivePerm) = 1) ↔ x = 1 from
      ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h,Subgroup.coe_one]⟩] using! h

lemma V_injective : Injective V := by
  intro i j h
  have hn : V i ≠ ⊥ := by rw [Ne, Subgroup.eq_bot_iff_card, card_V]; decide
  obtain ⟨x,hx,hx'⟩ := (Subgroup.bot_or_exists_ne_one (V i)).resolve_left hn
  have hc := ((mem_V i x).mp hx).2.resolve_left hx'
  have hk : (x : FivePerm).supportFinset.card = 4 := by
    rw [← sum_cycleType, hc]
    simp
  have he (l : Fin 5) (hl : x ∈ V l) :
      (x : FivePerm).supportFinset = ({l}ᶜ : Finset (Fin 5)) := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.subset_compl_singleton, mem_supportFinset_iff, not_not]
      exact ((mem_V _ _).mp hl).1
    · simp [hk, Finset.card_compl]
  have e := (he i hx).symm.trans (he j (h ▸ hx))
  simpa using e

lemma card_A5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

lemma sylow_card : 2 ^ (Nat.card A5).factorization 2 = 4 := by
  rw [card_A5, show 60 = 2 ^ 2 * 15 by decide, Nat.factorization_mul_apply_of_coprime (by decide),
    Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp

abbrev conjugate : FivePerm →* MulAut A5 := MulAut.conjNormal

lemma V_conj (σ : FivePerm) (i : Fin 5) : conjugate σ • V i = V (σ i) := by
  ext x
  obtain ⟨x, rfl⟩ := (conjugate σ).surjective x
  have h : (conjugate σ x : FivePerm) = σ * x * σ⁻¹ := MulAut.conjNormal_apply _ _
  have he : conjugate σ x ∈ conjugate σ • V i ↔ x ∈ V i :=
    Subgroup.mem_map_iff_mem (f := (conjugate σ).toMonoidHom) (conjugate σ).injective
  rw [he, mem_V, mem_V, h, cycleType_conj, Perm.mul_apply, Perm.mul_apply,
    show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, (conjugate σ).map_eq_one_iff, σ.injective.eq_iff]

lemma V_inner (x : A5) (i : Fin 5) : MulAut.conj x • V i = V ((x : FivePerm) i) := by
  have e : MulAut.conj x = conjugate (x : FivePerm) :=
    DFunLike.ext _ _ fun y ↦ Subtype.ext (MulAut.conjNormal_apply _ _).symm
  rw [e, V_conj]

lemma permutes_V (a : MulAut A5) (i : Fin 5) : ∃ j, a • V i = V j := by
  have h : Nat.card (a • V i : Subgroup A5) = 4 := by
    change Nat.card ((V i).map a.toMonoidHom) = _
    rw [Subgroup.card_map_of_injective a.injective, card_V]
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq A5
    (Sylow.ofCard (V i) ((card_V i).trans sylow_card.symm))
    (Sylow.ofCard (a • V i) (h.trans sylow_card.symm))
  have e : MulAut.conj g • V i = a • V i := congrArg Sylow.toSubgroup hg
  exact ⟨(g : FivePerm) i, e.symm.trans (V_inner _ _)⟩

/-- Every automorphism is conjugation by a unique permutation. -/
theorem conjugate_bijective : Bijective conjugate := by
  constructor
  · intro σ τ h
    apply Equiv.ext
    intro i
    apply V_injective
    rw [← V_conj, h, V_conj]
  intro a
  let f : Fin 5 → Fin 5 := fun i ↦ (permutes_V a i).choose
  have hf (i : Fin 5) : a • V i = V (f i) := (permutes_V a i).choose_spec
  have hi : Injective f := by
    intro i j h
    apply V_injective
    apply MulAction.injective a
    exact (hf i).trans ((congrArg V h).trans (hf j).symm)
  let σ : FivePerm := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  have he (x : A5) (i : Fin 5) :
      σ ((x : FivePerm) i) = (a x : FivePerm) (σ i) := by
    have h : a * MulAut.conj x = MulAut.conj (a x) * a := by
      apply DFunLike.ext
      intro y
      change a (x * y * x⁻¹) = a x * a y * (a x)⁻¹
      rw [map_mul, map_mul, map_inv]
    apply V_injective
    change V (f _) = V ((a x : FivePerm) (f i))
    rw [← hf, ← V_inner, ← mul_smul, h, mul_smul, hf, V_inner]
  refine ⟨σ, DFunLike.ext _ _ fun x ↦ Subtype.ext ?_⟩
  apply Equiv.ext
  intro i
  obtain ⟨i,rfl⟩ := σ.surjective i
  change (σ * (x : FivePerm) * σ⁻¹) (σ i) = (a x : FivePerm) (σ i)
  rw [Perm.mul_apply, Perm.mul_apply, show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, he]

end Five
end BeyondBox.QuotientLift
