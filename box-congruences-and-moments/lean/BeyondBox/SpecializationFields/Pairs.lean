module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Finite.Basic

/-!
# Ordered coincident pairs and simultaneous intersections
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {τ υ κ : Type*}

/-- A uniform bound for every finite subset of each fibre. -/
def BoundedFibres {κ : Type*} (f : τ → κ) (U : ℕ) : Prop :=
  ∀ k (S : Finset τ), (∀ t ∈ S, f t = k) → S.card ≤ U

theorem BoundedFibres.finite {κ : Type*} {f : τ → κ} {U : ℕ} (h : BoundedFibres f U)
    (k : κ) : {t | f t = k}.Finite := by
  by_contra hn
  obtain ⟨S, hS, he⟩ := Set.Infinite.exists_subset_card_eq hn (U+1)
  have := h k S fun _ ht => hS ht
  omega

/-- Parameters whose associated unmarked fibre is k. -/
def fibre (S : Finset τ) (f : τ → κ) (k : κ) := S.filter fun t => f t = k

def offPairs (S : Finset τ) (T : Finset υ) (f : τ → κ) (g : υ → κ)
    (R : τ → υ → Prop) : Finset (τ × υ) :=
  (S ×ˢ T).filter fun z => f z.1 = g z.2 ∧ ¬R z.1 z.2

variable {S S' : Finset τ} {T T' : Finset υ} {f : τ → κ} {g : υ → κ} {R : τ → υ → Prop}

@[simp] theorem mem_fibre {x : τ} {k : κ} :
    x ∈ fibre S f k ↔ x ∈ S ∧ f x = k := mem_filter

@[simp] theorem mem_offPairs {x : τ} {y : υ} :
    (x, y) ∈ offPairs S T f g R ↔ x ∈ S ∧ y ∈ T ∧ f x = g y ∧ ¬R x y := by
  simp [offPairs, and_assoc]

theorem fibre_sum (S : Finset τ) (f : τ → κ) :
    ∑ k ∈ S.image f, (fibre S f k).card = S.card :=
  (card_eq_sum_card_fiberwise fun _ => mem_image_of_mem f).symm

theorem BoundedFibres.card {U : ℕ} (h : BoundedFibres f U) (S : Finset τ) (k : κ) :
    (fibre S f k).card ≤ U := h k _ fun _ ht => (mem_fibre.mp ht).2

/-- Neither truncation is required to be invariant under a base change. -/
theorem offPairs_le {U V : ℕ} (hf : BoundedFibres f U) (hg : BoundedFibres g V)
    (S S' : Finset τ) (T T' : Finset υ) (R : τ → υ → Prop) :
    (offPairs S T f g R).card ≤ (offPairs S' T' f g R).card +
      (S \ S').card * V + (T \ T').card * U := by
  let a (x : τ) := (fibre T g (f x)).image fun y => (x,y)
  let b (y : υ) := (fibre S f (g y)).image fun x => (x,y)
  have ha := card_biUnion_le_card_mul (S \ S') a V
    fun x _ => card_image_le.trans (hg.card T (f x))
  have hb := card_biUnion_le_card_mul (T \ T') b U
    fun y _ => card_image_le.trans (hf.card S (g y))
  have hs : offPairs S T f g R ⊆ offPairs S' T' f g R ∪
      (S \ S').biUnion a ∪ (T \ T').biUnion b := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,he,hr⟩ := mem_offPairs.mp h
    by_cases hy' : y ∈ T'
    · apply mem_union_left
      by_cases hx' : x ∈ S'
      · exact mem_union_left _ (mem_offPairs.mpr ⟨hx',hy',he,hr⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩,
        mem_image.mpr ⟨y,mem_fibre.mpr ⟨hy,he.symm⟩,rfl⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,hy'⟩,
      mem_image.mpr ⟨x,mem_fibre.mpr ⟨hx,he⟩,rfl⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl ha)) hb))

/-- For inequivalent covers each common field has a retained witness
or is the image of one of the two discarded sets. -/
theorem intersection_le (S S' : Finset τ) (T T' : Finset υ) (f : τ → κ) (g : υ → κ) :
    (S.image f ∩ T.image g).card ≤
      (offPairs S' T' f g (fun _ _ => False)).card + (S \ S').card + (T \ T').card := by
  let p := offPairs S' T' f g (fun _ _ => False)
  have hs : S.image f ∩ T.image g ⊆
      p.image (fun z => f z.1) ∪ (S \ S').image f ∪ (T \ T').image g := by
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_inter.mp hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk₁
    obtain ⟨y,hy,he⟩ := mem_image.mp hk₂
    by_cases hy' : y ∈ T'
    · apply mem_union_left
      by_cases hx' : x ∈ S'
      · exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_offPairs.mpr
          ⟨hx',hy',he.symm,id⟩,rfl⟩)
      exact mem_union_right _ (mem_image_of_mem f (mem_sdiff.mpr ⟨hx,hx'⟩))
    exact mem_union_right _ (mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,hy'⟩,he⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le))

/-- If a base equivalence identifies the fibres, the field sets coincide exactly. -/
theorem image_eq_of_equivalent (e : τ ≃ υ) (hs : ∀ x, x ∈ S ↔ e x ∈ T)
    (he : ∀ x, g (e x) = f x) : S.image f = T.image g := by
  ext k
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨e x,(hs x).mp hx,he x⟩
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨x,rfl⟩ := e.surjective y
    exact mem_image.mpr ⟨x,(hs x).mpr hy,(he x).symm⟩

end BeyondBox.SpecializationFields
