module

public import BeyondBox.SpecializationFields.Generic
public import BeyondBox.SpecializationFields.Action

/-!
# The isomorphism scheme via the Galois action on all bijections
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

namespace FibreAlgebra

open SplitForm

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
    {τ υ : Type*} {m : ℕ} {K : Type} [Field K] {r : ℕ}
    {F G : SplitForm K r} {H : τ → ℝ} {J : υ → ℝ} {n : τ → ℕ} {n' : υ → ℕ}
    {A : PrimitiveChart F H n} {B : PrimitiveChart G J n'}
    {U : Numbered τ m} {V : Numbered υ m} {R : τ → υ → Prop}

def isomAction (E E' : Generic k L m) (U : Numbered τ m) (V : Numbered υ m)
    (φ : τ → υ) : FamilyAction (L ≃ₐ[k] L) τ (Perm m) where
  generic := bijections E.action E'.action
  fibre x := bijections (U.action x) (V.action (φ x))

/-- The geometric data identify the generic and special fibres of the
finite étale comparison cover. The extension clause is normalization for
an isomorphism of function fields. -/
structure GraphData (A : PrimitiveChart F H n) (B : PrimitiveChart G J n')
    (U : Numbered τ m) (V : Numbered υ m) (R : τ → υ → Prop)
    (valid : ∀ α : Type, FamilyAction (L ≃ₐ[k] L) τ α → Prop) where
  original : Generic k L m
  pullback : Transform K → Generic k L m
  transport : Transform K → τ → υ
  maps : ∀ M, F.Matches G M → RationalBase M → ∀ x y,
    graph A B M (x,y) → transport M x = y
  etale : ∀ M, F.Matches G M → RationalBase M →
    valid (Perm m) (isomAction original (pullback M) U V (transport M))
  normalization : ∀ M, F.Matches G M → RationalBase M →
    (original.field ≃ₐ[k] (pullback M).field) → ∀ x, R x (transport M x)

variable [FiniteDimensional k L] [IsGalois k L]
    {valid : ∀ α : Type, FamilyAction (L ≃ₐ[k] L) τ α → Prop}

/-- Turn the single fixed-cover input into the precise comparison data.
In particular, no separate thin-set bound for coincidences is needed. -/
def GraphData.schemes (D : GraphData A B U V R valid) (serre : Serre H valid) :
    RationalSchemes A B U.labels V.labels R where
  Cover := Transform K
  isom := id
  one M := F.Matches G M → RationalBase M →
    hasFixed (bijections D.original.action (D.pullback M).action)
  lift M x := hasFixed (bijections (U.action x) (V.action (D.transport M x)))
  represents := by
    intro M hm hr x y hxy he
    change hasFixed (bijections (U.action x) (V.action (D.transport M x)))
    rw [D.maps M hm hr x y hxy]
    exact fixed_of_label _ _ he
  extends_to_base := by
    intro M hm hr h x y hxy
    obtain ⟨e⟩ := (D.original.fixed_iff_iso (D.pullback M)).mp (h hm hr)
    rw [← D.maps M hm hr x y hxy]
    exact D.normalization M hm hr e x
  thin := by
    intro M hn
    have hm : F.Matches G M := by
      by_contra h
      exact hn (fun h' _ => (h h').elim)
    have hr : RationalBase M := by
      by_contra h
      exact hn (fun _ h' => (h h').elim)
    exact serre _ _ (D.etale M hm hr) (fun h => hn (fun _ _ => h))

end FibreAlgebra

end BeyondBox.SpecializationFields
