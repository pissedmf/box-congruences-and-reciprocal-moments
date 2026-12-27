module

public import BeyondBox.QuotientLift.Base
public import BeyondBox.QuotientLift.Counting

/-!
# The Galois interpretation of an unmarked lift
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Finset IntermediateField InfiniteGalois Topology

variable {G J : Type*} [Group G] [Group J] {proj : G →* J} {q : ΓQ →* J}

/-- The required extension contains the prescribed base field, with its
quotient map compatible with the marked action on that field. -/
def IsFixed (proj : G →* J) (q : ΓQ →* J) (E : Inside) : Prop :=
  ∃ _h : IsGalois ℚ E, fixedField q.ker ≤ E ∧
    ∃ e : Gal(E/ℚ) ≃* G, ∀ s : ΓQ, proj (e (AlgEquiv.restrictNormalHom E s)) = q s

lemma IsFixed.group {E : Inside} (h : IsFixed proj q E) : HasGroup G E := by
  obtain ⟨hg,_,e,_⟩ := h
  exact ⟨hg,⟨e⟩⟩

/-- A continuous lift cuts out a finite Galois extension with the given quotient. -/
theorem Realization.field {f : ΓQ →* G} (h : Realization proj q f) :
    FiniteDimensional ℚ (fixedField f.ker) ∧ IsFixed proj q (fixedField f.ker) := by
  have := closure_galois
  let E := fixedField f.ker
  have ho := kernel_open h.cont
  have he : E.fixingSubgroup = f.ker := recover_subgroup _ ho
  have hi : FiniteDimensional ℚ E := by
    rw [← isOpen_iff_finite, he]
    exact ho
  have ht : f.ker ≤ q.ker := by
    intro s hs
    rw [MonoidHom.mem_ker, ← h.over, MonoidHom.mem_ker.mp hs, map_one]
  have : IsGalois ℚ E := IsGalois.of_fixedField_normal_subgroup f.ker
  let r : ΓQ →* Gal(E/ℚ) := AlgEquiv.restrictNormalHom E
  have hk : f.ker = r.ker := he.symm.trans E.restrictNormalHom_ker.symm
  let a := QuotientGroup.liftEquiv f.ker (AlgEquiv.restrictNormalHom_surjective Qbar) hk
  let b := QuotientGroup.liftEquiv f.ker h.onto rfl
  refine ⟨hi,inferInstance,fixedField_antitone ht,a.symm.trans b,fun s ↦ ?_⟩
  change proj (b (a.symm (a s))) = q s
  rw [a.symm_apply_apply]
  exact h.over s

/-- Hermite finiteness and the closed-subgroup correspondence supply
the finite-sample inequality used in the dyadic argument. -/
theorem count_fields (L : Arithmetic proj q)
    (hd : ∀ f, Realization proj q f → L.disc f.ker = absDisc (fixedField f.ker))
    (P : Inside → Prop) (hp : ∀ E, IsFixed proj q E → P E) :
    Families.Counts L (fieldCount P) := by
  intro X s hs
  have hopen (H : Subgroup ΓQ) (hH : H ∈ s) : IsOpen (H : Set ΓQ) := by
    obtain ⟨f,hf,rfl,_⟩ := hs H hH
    exact kernel_open hf.cont
  have hin : Set.InjOn fixedField (s : Set (Subgroup ΓQ)) := by
    intro H hH K hK h
    rw [← recover_subgroup H (hopen H hH), ← recover_subgroup K (hopen K hK), h]
  have hsub : s.image fixedField ⊆ fields P X := by
    intro E hE
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hE
    obtain ⟨f,hf,rfl,hx⟩ := hs H hH
    rw [hd f hf] at hx
    exact mem_fields.mpr ⟨hf.field.1,hp _ hf.field.2,hx⟩
  unfold fieldCount
  rw [← card_image_of_injOn hin]
  exact Nat.cast_le.mpr (card_le_card hsub)
end BeyondBox.QuotientLift
