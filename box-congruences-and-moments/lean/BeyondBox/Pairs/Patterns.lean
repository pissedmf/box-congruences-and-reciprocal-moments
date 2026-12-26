module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Counting simultaneous values of a family of linear forms
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Pairs

variable {M α : Type*} [AddCommGroup M] [Module ℝ M]

def profiles (s : Finset α) (f : α → M →ₗ[ℝ] ℝ) (U : Submodule ℝ M) :=
  s.image fun i => (f i).domRestrict U

variable (s : Finset α) (f : α → M →ₗ[ℝ] ℝ)

theorem blank : (profiles s f ⊥).card ≤ 1 := by
  rw [card_le_one]
  intro u _ v _
  ext x
  have h : x = 0 := Subtype.ext x.property
  rw [h,map_zero,map_zero]

theorem expand (U : Submodule ℝ M) (v : M) :
    (profiles s f (U ⊔ Submodule.span ℝ {v})).card ≤
      (profiles s f U).card * (s.image fun x => f x v).card := by
  let W := U ⊔ Submodule.span ℝ {v}
  let p : U →ₗ[ℝ] W := Submodule.inclusion le_sup_left
  let u : W := ⟨v,Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
  rw [← card_product]
  refine card_le_card_of_injOn (fun g : W →ₗ[ℝ] ℝ => (g.comp p, g u)) ?_ ?_
  · rintro _ hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,mem_image.mpr ⟨i,hi,rfl⟩⟩
  intro g _ h _ he
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  ext x
  obtain ⟨y,hy,z,hz,hx⟩ := Submodule.mem_sup.mp x.property
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have eq : p ⟨y,hy⟩ + c • u = x := Subtype.ext hx
  rw [← eq,map_add,map_add,map_smul,map_smul,
    show g u = h u from hb,show g (p ⟨y,hy⟩) = h (p ⟨y,hy⟩) from
      DFunLike.congr_fun (show g.comp p = h.comp p from ha) ⟨y,hy⟩]

variable [FiniteDimensional ℝ M]

theorem measure_more (U V : Submodule ℝ M) (R : Set M)
    (hu : U ≤ V) (hv : Submodule.span ℝ R = V) (H : ℝ)
    (h : ∀ v ∈ R, ((s.image fun x => f x v).card : ℝ) ≤ H) :
    ((profiles s f V).card:ℝ) ≤ (profiles s f U).card *
      H ^ (finrank ℝ V - finrank ℝ U) := by
  induction hd : (finrank ℝ V - finrank ℝ U) generalizing U with
  | zero =>
    have he : U = V := by
      by_contra hn
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu hn)
      omega
    rw [he,pow_zero,mul_one]
  | succ n ih =>
    obtain ⟨v,hvR,hvU⟩ : ∃ v ∈ R, v ∉ U := by
      by_contra! hh
      have he : V ≤ U := hv ▸ Submodule.span_le.mpr hh
      have := Submodule.finrank_mono he
      omega
    have hn : 0 ≤ H := le_trans (by positivity) (h _ hvR)
    let W := U ⊔ Submodule.span ℝ {v}
    have hw : W ≤ V :=
      sup_le hu (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (hv ▸ Submodule.subset_span hvR)))
    have hr : finrank ℝ W = finrank ℝ U + 1 := Submodule.finrank_sup_span_singleton hvU
    refine (ih W hw (by omega)).trans ?_
    rw [pow_succ',← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (by exact_mod_cast expand s f U v)
      (mul_le_mul_of_nonneg_left (h _ hvR) (Nat.cast_nonneg _))

end BeyondBox.Pairs
