module

public import BeyondBox.ModularMoment.Uniform
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Exact transport across finite specialization
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {R : Type*} [CommRing R] {t p s : ℕ}

/-- The conclusion used from Vu, Wood and Wood, Mapping incidences,
Theorem 1.1 (arXiv:0711.4407). No density assertion is needed. -/
def MappingIncidences (R : Type*) [CommRing R] [IsDomain R] [CharZero R] : Prop :=
  ∀ (A : Finset R) (L : Finset (Subring.closure (A : Set R))), 0 ∉ L →
    ∀ (M : ℕ), ∃ p : ℕ, p.Prime ∧ M < p ∧
      ∃ f : Subring.closure (A : Set R) →+* ZMod p, ∀ x ∈ L, f x ≠ 0

/-- A simultaneous finite injection, obtained by avoiding the nonzero
members of the difference set. -/
theorem finite_injection [IsDomain R] [CharZero R] (h : MappingIncidences R)
    (A : Finset R) (S : Finset (Subring.closure (A : Set R))) (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧
      ∃ f : Subring.closure (A : Set R) →+* ZMod p, Set.InjOn f (S : Set _) := by
  obtain ⟨p,hp,hm,f,hf⟩ := h A ((S-S).erase 0) (notMem_erase _ _) M
  refine ⟨p,hp,hm,f,?_⟩
  intro x hx y hy he
  by_contra hn
  have hl : x-y ∈ (S-S).erase 0 :=
    mem_erase.mpr ⟨sub_ne_zero.mpr hn,mem_sub.mpr ⟨x,hx,y,hy,rfl⟩⟩
  exact hf _ hl (by rw [map_sub,he,sub_self])

/-- Reindexing a sumset by pairs is independent of the choice of
representative for each sum. -/
theorem double_image [DecidableEq R] {α : Type*} [Fintype α] (b : α → R) :
    univ.image b + univ.image b =
      univ.image (fun v : α × α => b v.1 + b v.2) := by
  ext u
  constructor
  · intro hu
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  · intro hu
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hu
    exact mem_add.mpr ⟨_,mem_image_of_mem b (mem_univ i),_,mem_image_of_mem b (mem_univ j),rfl⟩

theorem values_map {S α : Type*} [CommRing S] (f : R →+* S) (k : Fin t → ℕ)
    (a : α → R) (x : Fin s → α) (j : Fin t) :
    values k (fun i => f (a i)) x j = f (values k a x j) := by
  simp [values,map_sum]

theorem matching_preserved {α S : Type*} [Fintype α] [CommRing S]
    (k : Fin t → ℕ) (a : α → R) (b : α → S) (w : α → ℂ)
    (he : ∀ x y : Fin s → α, values k a x = values k a y ↔ values k b x = values k b y) :
    matching k a w s = matching k b w s := by
  unfold matching
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [he]

/-- The prime and the map are chosen before the weights. The complete
doubling constant and every equality of power-sum vectors are preserved. -/
theorem specialize [IsDomain R] [CharZero R] (h : MappingIncidences R)
    (k : Fin t → ℕ) (A : Finset R) (s M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ ∃ a : A → ZMod p, Function.Injective a ∧
      (univ.image a + univ.image a).card = (A+A).card ∧
      ∀ w : A → ℂ, matching k (fun x : A => (x : R)) w s = matching k a w s := by
  let U := Subring.closure (A : Set R)
  let b (x : A) : U := ⟨x, Subring.subset_closure x.property⟩
  let pair (v : A × A) := b v.1 + b v.2
  let coord (v : (Fin s → A) × Fin t) := values k b v.1 v.2
  let S := univ.image b ∪ univ.image pair ∪ univ.image coord
  obtain ⟨p,hp,hm,f,hf⟩ := finite_injection h A S M
  have hb (x : A) : b x ∈ S :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem b (mem_univ x)))
  have hc (x : Fin s → A) (j : Fin t) : values k b x j ∈ S :=
    mem_union_right _ (mem_image_of_mem coord (mem_univ (x,j)))
  refine ⟨p,hp,hm,(fun x => f (b x)),?_,?_,?_⟩
  · intro x y he
    exact Subtype.ext (congrArg U.subtype (hf (hb x) (hb y) he))
  · have hv : univ.image (fun x : A => U.subtype (b x)) = A := by
      ext z
      exact ⟨fun hz => by
        obtain ⟨x,_,rfl⟩ := mem_image.mp hz
        exact x.property, fun hz => mem_image.mpr ⟨⟨z,hz⟩,mem_univ _,rfl⟩⟩
    have hi : Set.InjOn f (univ.image pair : Finset U) :=
      fun _ hx _ hy => hf (mem_union_left _ (mem_union_right _ hx))
        (mem_union_left _ (mem_union_right _ hy))
    calc
      _ = ((univ.image pair).image f).card := by rw [double_image,image_image]; simp only [Function.comp_def,pair,map_add]
      _ = (univ.image pair).card := card_image_iff.mpr hi
      _ = ((univ.image pair).image U.subtype).card :=
        (card_image_of_injective _ U.subtype_injective).symm
      _ = (univ.image (fun x : A => U.subtype (b x)) +
          univ.image (fun x : A => U.subtype (b x))).card := by
        rw [double_image,image_image]; simp only [Function.comp_def,pair,map_add]
      _ = _ := by rw [hv]
  · intro w
    refine matching_preserved _ _ _ _ fun x y => ?_
    change values k (fun i => U.subtype (b i)) x = values k (fun i => U.subtype (b i)) y ↔ _
    simp only [funext_iff, values_map]
    exact ⟨fun he j => congrArg f (U.subtype_injective (he j)),
      fun he j => congrArg U.subtype (hf (hc x j) (hc y j) (he j))⟩

end BeyondBox.ModularMoment
