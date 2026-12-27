module

public import BeyondBox.SquareSieve.Absolute
public import BeyondBox.SquareSieve.Consequences

/-!
# Canonical number field witnesses for the distinct squarefree parameters
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Function

theorem card_of_same_ker {A B C : Type*} [Group A] [Group B] [Group C]
    {f : A →* B} {g : A →* C} (hf : Surjective f) (hg : Surjective g)
    (hker : f.ker = g.ker) (S : Subgroup A) :
    Nat.card (S.map f) = Nat.card (S.map g) := by
  let e := (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (QuotientGroup.liftEquiv f.ker hg hker)
  have he : e.toMonoidHom.comp f = g := by
    ext x
    change e (f x) = g x
    have hx : (QuotientGroup.quotientKerEquivOfSurjective f hf) (QuotientGroup.mk x) = f x :=
      rfl
    rw [← hx]
    unfold e
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl
  rw [← Subgroup.card_map_of_injective (K := S.map f) (f := e.toMonoidHom) e.injective,
    Subgroup.map_map,he]

def inertiaSize (E : QField) [IsGalois ℚ E] (v : PrimePlaces) (p : ℕ) : ℕ :=
  Nat.card ((absoluteInertia (v.v p)).map
    (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ClosureQ) E))

theorem profile_inertia {v : PrimePlaces} {n : ℕ} {ρ : GQ →* A5}
    (h : Profile v.data n ρ) [IsGalois ℚ (fixedOf ρ.ker)] {p : ℕ} (hp : p.Prime) :
    inertiaSize (fixedOf ρ.ker) v p = if p ∣ n then 2 else 1 := by
  let E := fixedOf ρ.ker
  let f := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ClosureQ) E
  have he : f.ker = ρ.ker := E.restrictNormalHom_ker.trans (fix_open h.opened)
  change Nat.card ((v.data.inertia p).map f) = _
  rw [card_of_same_ker (AlgEquiv.restrictNormalHom_surjective ClosureQ) h.onto he]
  split
  · exact h.inertia_card hp ‹_›
  · rw [(Subgroup.map_eq_bot_iff _).mpr (h.off p hp ‹_›),Subgroup.card_bot]

def GoodRegular (E : QField) : Prop :=
  NumberField E ∧ IsGalois ℚ E ∧ NumberField.IsTotallyReal E ∧
    Module.finrank ℚ E = 60 ∧ Nonempty ((E ≃ₐ[ℚ] E) ≃* A5)

def GoodQuintic (L : QField) : Prop :=
  NumberField L ∧ NumberField.IsTotallyReal L ∧ Module.finrank ℚ L = 5 ∧
    GoodRegular (IntermediateField.normalClosure ℚ L ClosureQ)

def GoodQuinticDisc (D : ℕ) : Prop := ∃ L : QField, GoodQuintic L ∧ absoluteDisc L = D

/-- The distinct parameters of the theorem, with actual subfields of Qbar. -/
def Parameter (v : PrimePlaces) (a n : ℕ) : Prop :=
  1 < n ∧ Squarefree n ∧ n % 4 = a ∧
  ∃ E L : QField, ∃ g : IsGalois ℚ E, GoodRegular E ∧ GoodQuintic L ∧
    L ≤ E ∧ IntermediateField.normalClosure ℚ L ClosureQ = E ∧
    absoluteDisc E = n ^ 30 ∧ absoluteDisc L = n ^ 2 ∧
    ∀ p : ℕ, p.Prime → (p ∣ n → 5 < p) ∧
      @inertiaSize E g v p = if p ∣ n then 2 else 1

theorem parameters {v : PrimePlaces} {a n : ℕ} (h : RealizedFields v.data a n) :
    Parameter v a n := by
  obtain ⟨hn,hs,hc,ρ,hρ,hr,hi,hcore,he,hl⟩ := h
  have ho := hρ.opened
  have hq := quintic_open ho hρ.onto
  have hE : IsGalois ℚ (fixedOf ρ.ker) := galois_open ho
  have hg : GoodRegular (fixedOf ρ.ker) :=
    ⟨number_open ho,hE,(real_open ho).mpr hρ.real,(rank_open ho).trans hr,
      iso_open ho hρ.onto⟩
  have hncl := quintic_closure ho hρ.onto
  have hincl : ρ.ker ≤ quintic ρ := by rw [← hcore]; exact Subgroup.normalCore_le _
  refine ⟨hn,hs,hc,fixedOf ρ.ker,fixedOf (quintic ρ),hE,hg,
    ⟨number_open hq,(real_open hq).mpr (hρ.real.trans hincl),(rank_open hq).trans hi,?_⟩,
    ?_,hncl,he,hl,fun p hp => ⟨fun hd => (hρ.ramified p hp hd).1,profile_inertia hρ hp⟩⟩
  · rwa [hncl]
  · rw [le_fields_iff,fix_open hq,fix_open ho]; exact hincl

end BeyondBox.SquareSieve
