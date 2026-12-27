module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

/-!
# The cost of identifying vectors under a finite group
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRank

/-- A primitive vector has the two simultaneous signs and the rational
projective symmetries of its binary form. Exceptional vectors have
nontrivial projective stabilizer. -/
structure Chart (A D : Type*) where
  twist : A → D
  height : A → ℝ
  order : ℕ
  pos : 0 < order
  orbit : A → Finset A
  same : ∀ x y, y ∈ orbit x → twist y = twist x
  upper : ∀ x, #(orbit x) ≤ 2 * order
  exceptional : Finset A
  free : ∀ x, x ∉ exceptional → #(orbit x) = 2 * order

namespace Chart

variable {A D : Type*} (C C' : Chart A D)

def high (S : Finset A) (P : ℝ) := S.filter fun x => P < C.height x

def labels (S : Finset A) := S.image C.twist

theorem lower (S : Finset A) (hS : ∀ x ∈ S, C.orbit x ⊆ S) :
    2 * C.order * #(C.labels S) ≤ #S + 2 * C.order * #C.exceptional := by
  let E := C.exceptional.image C.twist
  let G := S.filter (fun x => C.twist x ∉ E)
  have hG : 2 * C.order * #(C.labels G) ≤ #G := by
    apply Finset.mul_card_image_le_card
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨xs, hxe⟩ := mem_filter.mp hx
    have hx' : x ∉ C.exceptional := fun h => hxe (mem_image_of_mem _ h)
    rw [← C.free x hx']
    apply card_le_card
    intro y hy
    have he := C.same x y hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hS x xs hy, by rwa [he]⟩, he⟩
  have hsub : C.labels S ⊆ C.labels G ∪ E := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    by_cases h : C.twist x ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩))
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have hmul := Nat.mul_le_mul_left (2 * C.order) hle
  rw [Nat.mul_add] at hmul
  exact hmul.trans (Nat.add_le_add (hG.trans (card_le_card (filter_subset _ _)))
    (Nat.mul_le_mul_left _ card_image_le))

/-- A list containing all small collisions outside the orbit graphs. -/
def Includes (P : ℝ) (B : Finset (A × A)) : Prop :=
  ∀ x y, C.height x ≤ P → C.height y ≤ P →
    C.twist x = C.twist y → y ∉ C.orbit x → (x,y) ∈ B

theorem upper_cost (S : Finset A) (P : ℝ) (B : Finset (A × A))
    (hB : C.Includes P B) :
    #S ≤ 2 * C.order * #(C.labels S) + #(C.high S P) + #B := by
  let E := C.high S P ∪ B.image Prod.snd
  let G := S \ E
  have small (x : A) (hx : x ∈ G) : C.height x ≤ P := by
    obtain ⟨hs, he⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun h => he (mem_union_left _ (mem_filter.mpr ⟨hs,h⟩))
  have hG : #G ≤ 2 * C.order * #(C.labels G) := by
    apply Finset.card_le_mul_card_image
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    refine le_trans (card_le_card ?_) (C.upper x)
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    by_contra ho
    apply (mem_sdiff.mp hy).2
    exact mem_union_right _ (mem_image_of_mem Prod.snd
      (hB x y (small x hx) (small y hy) he.symm ho))
  have h₁ : #G ≤ 2 * C.order * #(C.labels S) :=
    hG.trans (Nat.mul_le_mul_left _ (card_le_card (image_subset_image sdiff_subset)))
  have h₂ : #(S ∩ E) ≤ #(C.high S P) + #B :=
    (card_le_card inter_subset_right).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hs : #G + #(S ∩ E) = #S := card_sdiff_add_card_inter ..
  omega

def IncludesCross (P : ℝ) (B : Finset (A × A)) : Prop :=
  ∀ x y, C.height x ≤ P → C'.height y ≤ P → C.twist x = C'.twist y → (x,y) ∈ B

theorem cross_cost (S T : Finset A) (P : ℝ) (B : Finset (A × A))
    (hB : C.IncludesCross C' P B) :
    #(C.labels S ∩ C'.labels T) ≤ #(C.high S P) + #(C'.high T P) + #B := by
  let L := C.labels (C.high S P)
  let R := C'.labels (C'.high T P)
  let M := B.image (fun z => C.twist z.1)
  have hsub : C.labels S ∩ C'.labels T ⊆ L ∪ R ∪ M := by
    intro d hd
    obtain ⟨hs, ht⟩ := mem_inter.mp hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, he⟩ := mem_image.mp ht
    rcases lt_or_ge P (C.height x) with hl | hl
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _
        (mem_filter.mpr ⟨hx, hl⟩)))
    rcases lt_or_ge P (C'.height y) with hr | hr
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨y,mem_filter.mpr ⟨hy,hr⟩,he⟩))
    exact mem_union_right _ (mem_image.mpr ⟨(x,y), hB x y hl hr he.symm, rfl⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      card_image_le))

end Chart
end BeyondBox.TwistRank
