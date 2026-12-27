module

public import BeyondBox.FieldProducts.Subfields
public import BeyondBox.FieldProducts.Twists

/-!
# Twist fibres with unmarked number fields
-/

@[expose] public section

noncomputable section

open Function Finset IntermediateField
open scoped Classical

namespace BeyondBox.FieldProducts


variable {G : Type*} [Group G]

/-- Surjections cutting out the same field differ by an automorphism. -/
theorem same_kernel {f g : Absolute →* G} (hf : Surjective f) (hg : Surjective g)
    (he : f.ker = g.ker) :
    ∃ a : MulAut G, a.toMonoidHom.comp f = g := by
  let e₁ := QuotientGroup.liftEquiv f.ker hf rfl
  let e₂ := QuotientGroup.liftEquiv f.ker hg he
  refine ⟨e₁.symm.trans e₂, MonoidHom.ext fun x ↦ ?_⟩
  change e₂ (e₁.symm (e₁ x)) = g x
  rw [e₁.symm_apply_apply]
  rfl

variable (G)

/-- A choice of marking, whenever this field occurs. -/
def marking (E : Inside) : Absolute →* G :=
  if h : ∃ f : Absolute →* G, Surjective f ∧ f.ker = E.fixingSubgroup then h.choose else 1

theorem mark_recover (f : Absolute →* G) (ho : IsOpen (f.ker : Set Absolute))
    (hs : Surjective f) :
    ∃ a : MulAut G, a.toMonoidHom.comp (marking G (fixedField f.ker)) = f := by
  let H : ClosedSubgroup Absolute := ⟨f.ker, f.ker.isClosed_of_isOpen ho⟩
  have hk : (fixedField f.ker).fixingSubgroup = f.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have h : ∃ g : Absolute →* G, Surjective g ∧ g.ker = (fixedField f.ker).fixingSubgroup :=
    ⟨f, hs, hk.symm⟩
  rw [marking, dite_eq_left h]
  exact same_kernel h.choose_spec.1 hs (h.choose_spec.2.trans hk)

/-- The geometric data used for a single factor. The uniformity theorem
is applied to the rational points of an individual twist, given by its
Galois descent equation. -/
structure Deck where
  C : Type
  base : C → ℕ × ℕ
  left : Absolute → C → C
  right : C → G → C
  H : ℕ
  uniform : ∀ f : Absolute →* G, IsOpen (f.ker : Set Absolute) → Surjective f →
    ∃ s : Finset C, s.card ≤ H ∧ ∀ z, (∀ γ, left γ z = right z (f γ)) → z ∈ s

namespace Deck

variable {G} (D : Deck G)

/-- Parameters contributed by one twisted curve. -/
def parameters (f : Absolute →* G) : Finset (ℕ × ℕ) :=
  if h : IsOpen (f.ker : Set Absolute) ∧ Surjective f then
    (D.uniform f h.1 h.2).choose.image D.base
  else ∅

theorem parameters_card (f : Absolute →* G) : (D.parameters f).card ≤ D.H := by
  unfold parameters
  split
  next h => exact card_image_le.trans (D.uniform f h.1 h.2).choose_spec.1
  next => simp

variable [Finite G]

def twists (E : Inside) : Finset (Finset (ℕ × ℕ)) :=
  let : Finite (MulAut G) :=
    Finite.of_injective (fun g : MulAut G ↦ (⇑g : G → G)) DFunLike.coe_injective
  let := Fintype.ofFinite (MulAut G)
  univ.image fun a : MulAut G ↦ D.parameters (a.toMonoidHom.comp (marking G E))

theorem twists_card (E : Inside) : (D.twists E).card ≤ Nat.card (MulAut G) := by
  let : Finite (MulAut G) :=
    Finite.of_injective (fun g : MulAut G ↦ (⇑g : G → G)) DFunLike.coe_injective
  let := Fintype.ofFinite (MulAut G)
  unfold twists
  exact card_image_le.trans (by rw [card_univ, Nat.card_eq_fintype_card])

theorem twists_points (E : Inside) {s} (hs : s ∈ D.twists E) : s.card ≤ D.H := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hs
  exact D.parameters_card _

theorem parameters_cover (x : ℕ × ℕ) (f : Absolute →* G)
    (ho : IsOpen (f.ker : Set Absolute)) (hs : Surjective f)
    (hp : ∃ z, D.base z = x ∧ ∀ γ, D.left γ z = D.right z (f γ)) :
    ∃ t ∈ D.twists (fixedField f.ker), x ∈ t := by
  let : Finite (MulAut G) :=
    Finite.of_injective (fun g : MulAut G ↦ (⇑g : G → G)) DFunLike.coe_injective
  let := Fintype.ofFinite (MulAut G)
  obtain ⟨z, rfl, hz⟩ := hp
  obtain ⟨a, ha⟩ := mark_recover G f ho hs
  refine ⟨D.parameters f, mem_image.mpr ⟨a, mem_univ _, congrArg D.parameters ha⟩, ?_⟩
  rw [parameters, dite_eq_left ⟨ho, hs⟩]
  exact mem_image_of_mem _ ((D.uniform f ho hs).choose_spec.2 z hz)

end Deck

end BeyondBox.FieldProducts
