module

public import BeyondBox.SpecializationFields.Descent
public import BeyondBox.SpecializationFields.Orbit
public import Mathlib.Data.Fintype.Perm

/-!
# Finite projective symmetries and descent of the isomorphism scheme
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

open SplitForm

variable {K : Type*} [Field K] {r : ℕ} {τ υ κ : Type*}
    {F G : SplitForm K r} {H : τ → ℝ} {J : υ → ℝ} {n : τ → ℕ} {m : υ → ℕ}
    {A : PrimitiveChart F H n} {B : PrimitiveChart G J m}

theorem SplitForm.Encodes.injective {M : Transform K} {u : Fin r → Fin r}
    (h : F.Encodes G u M) : Function.Injective u := by
  intro i j he
  by_contra hn
  apply image_independent M (F.distinct i j hn)
  apply wedge_trans (G.nonzero (u j)) _ (h j)
  rw [wedge_swap, ← he, h i, neg_zero]

/-- The number of distinct projective graphs identifying the two branch sets
is at most r factorial, uniformly in all scalar coefficients. -/
theorem graph_count {α : Type*} [Fintype α] (M : α → Transform K) (hr : 3 ≤ r)
    (hM : ∀ i, F.Matches G (M i))
    (faithful : ∀ i j, (∀ z, wedge (M i z) (M j z) = 0) → i = j) :
    Fintype.card α ≤ r.factorial := by
  choose f hf using fun i => F.has_code G (hM i)
  let e (i : α) := Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (hf i).injective)
  have hi : Function.Injective e := by
    intro i j h
    have he : f i = f j := congrArg (fun g : Equiv.Perm (Fin r) => g.toFun) h
    exact faithful i j (F.common_code G hr (he ▸ hf i) (hf j))
  simpa only [Fintype.card_equiv (Equiv.refl (Fin r)), Fintype.card_fin] using
    Fintype.card_le_of_injective e hi

theorem symmetry_of_linear {Γ : Type*} [Group Γ] [MulAction Γ τ]
    (A : PrimitiveChart F H n) (f : τ → κ)
    (M : Γ → Transform K) (ha : ∀ γ x, wedge (M γ (A.pt x)) (A.pt (γ • x)) = 0)
    (effective : ∀ γ, (∀ z, wedge (M γ z) z = 0) → γ = 1)
    (hinv : ∀ (γ : Γ) x, f (γ • x) = f x) : Symmetry Γ f := by
  refine ⟨hinv,?_⟩
  intro γ hg S hs
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
  have hfix (v : τ) (hv : v ∈ S) : wedge (M γ (A.pt v)) (A.pt v) = 0 := by
    simpa only [hs v hv] using ha γ v
  apply hg
  apply effective
  exact three_point_rigidity (M γ) (LinearEquiv.refl K (Plane K))
    (A.independent x y hxy) (A.independent x z hxz) (A.independent z y hyz.symm)
    (hfix x hx) (hfix y hy) (hfix z hz)

variable (A B)
    (f : τ → κ) (g : υ → κ) (R : τ → υ → Prop)

/-- The geometric input is needed only for maps actually defined over Q.
A degree-one component extends by normalization. For the remaining covers
the count used here is Serre, Topics in Galois Theory, Proposition 3.4.2. -/
structure RationalSchemes where
  Cover : Type
  isom : Transform K → Cover
  one : Cover → Prop
  lift : Cover → τ → Prop
  represents : ∀ M, F.Matches G M → RationalBase M → ∀ x y,
    graph A B M (x,y) → f x = g y → lift (isom M) x
  extends_to_base : ∀ M, F.Matches G M → RationalBase M → one (isom M) → ∀ x y,
    graph A B M (x,y) → R x y
  thin : ∀ c, ¬one c → ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 1 ≤ P →
    ∀ S : Finset τ, (∀ x ∈ S, H x ≤ P ∧ lift c x) → (S.card : ℝ) ≤ C * P

variable {A B f g R}

def RationalSchemes.toIsom (E : RationalSchemes A B f g R) (hr : 3 ≤ r) :
    IsomSchemes A B f g R where
  Cover := E.Cover
  isom := E.isom
  one := E.one
  lift := E.lift
  represents M h h' := E.represents M h (h'.rational hr)
  extends_to_base M h h' := E.extends_to_base M h (h'.rational hr)
  thin := E.thin

end BeyondBox.SpecializationFields
