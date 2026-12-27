module

public import BeyondBox.SpecializationFields.Pairs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Symmetry graphs, complete orbits and exceptional fields
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

variable (Γ : Type*) [Group Γ] [Fintype Γ] {τ κ : Type*} [MulAction Γ τ]

def sameOrbit (x y : τ) : Prop := ∃ γ : Γ, γ • x = y

def freeAt (x : τ) : Prop := Function.Injective fun γ : Γ => γ • x

/-- Single free orbit in the whole parameter space, without a height restriction. -/
def regularFibre (f : τ → κ) (k : κ) : Prop :=
  ∃ x, f x = k ∧ freeAt Γ x ∧ ∀ y, f y = k ↔ sameOrbit Γ x y

def exceptional (S : Finset τ) (f : τ → κ) :=
  (S.image f).filter fun k => ¬ regularFibre Γ f k

/-- Geometric action on the base. Every nonidentity element fixes at most two points. -/
structure Symmetry (f : τ → κ) : Prop where
  invariant : ∀ (γ : Γ) x, f (γ • x) = f x
  fixed : ∀ γ : Γ, γ ≠ 1 → ∀ S : Finset τ, (∀ x ∈ S, γ • x = x) → S.card ≤ 2

/-- The discriminant constraint is a union of complete fibres. -/
def Complete (S : Finset τ) (f : τ → κ) : Prop := ∀ x, f x ∈ S.image f → x ∈ S

variable {Γ} {f : τ → κ} {S : Finset τ} {k : κ}

theorem Symmetry.nonfree_le (e : Symmetry Γ f) (S : Finset τ) :
    (S.filter fun x => ¬freeAt Γ x).card ≤ Fintype.card Γ * 2 := by
  let a (γ : Γ) := S.filter fun x => γ • x = x
  let u := (univ : Finset Γ).erase 1
  have hs : (S.filter fun x => ¬freeAt Γ x) ⊆ u.biUnion a := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    by_contra hz
    apply hn
    intro g h he
    by_contra hh
    apply hz
    have hm : g⁻¹ * h ≠ 1 := fun h₁ => hh (inv_mul_eq_one.mp h₁)
    refine mem_biUnion.mpr ⟨_,mem_erase.mpr ⟨hm,mem_univ _⟩,
      mem_filter.mpr ⟨hx,?_⟩⟩
    change g • x = h • x at he
    rw [mul_smul, ← he, inv_smul_smul]
  exact (card_le_card hs).trans ((card_biUnion_le_card_mul u a 2 fun γ h =>
    e.fixed γ (mem_erase.mp h).1 _ fun _ hx => (mem_filter.mp hx).2).trans
      (Nat.mul_le_mul_right _ (card_le_univ _)))

theorem regularFibre.card (hr : regularFibre Γ f k) (hS : Complete S f)
    (hk : k ∈ S.image f) : (fibre S f k).card = Fintype.card Γ := by
  obtain ⟨x, _, hx, h⟩ := hr
  have he : fibre S f k = univ.image (fun γ : Γ => γ • x) := by
    ext y
    rw [mem_fibre, mem_image]
    constructor
    · rintro ⟨_, hy⟩
      obtain ⟨g,hg⟩ := (h y).mp hy
      exact ⟨g,mem_univ _,hg⟩
    · rintro ⟨g,_,hg⟩
      have hy := (h y).mpr ⟨g,hg⟩
      exact ⟨hS y (hy.symm ▸ hk),hy⟩
  rw [he, card_image_of_injective _ hx, card_univ]

theorem Symmetry.exceptional_le (e : Symmetry Γ f) (hS : Complete S f) :
    (exceptional Γ S f).card ≤ (offPairs S S f f (sameOrbit Γ)).card + Fintype.card Γ * 2 := by
  let p := offPairs S S f f (sameOrbit Γ)
  let u := S.filter fun x => ¬freeAt Γ x
  have hs : exceptional Γ S f ⊆ p.image (fun z => f z.1) ∪ u.image f := by
    intro k hk
    obtain ⟨hm, hn⟩ := mem_filter.mp hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    by_cases h : freeAt Γ x
    · apply mem_union_left
      by_contra hj
      apply hn
      refine ⟨x,rfl,h,fun y => ⟨?_,?_⟩⟩
      · intro hy
        by_contra hh
        apply hj
        have hs' := hS y (by rw [hy]; exact mem_image_of_mem _ hx)
        exact mem_image.mpr ⟨(x,y),mem_offPairs.mpr ⟨hx,hs',hy.symm,hh⟩,rfl⟩
      · rintro ⟨g,rfl⟩
        exact e.invariant _ _
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_image_le.trans (e.nonfree_le S))))

/-- All but the exceptional fields contribute exactly the free orbit size. -/
theorem moment_discrepancy (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ τ]
    {U : ℕ} (hu : BoundedFibres f U) (hS : Complete S f) (j : ℕ) :
    |(∑ k ∈ S.image f, ((fibre S f k).card : ℝ) ^ j) -
      (Fintype.card Γ : ℝ) ^ j * (S.image f).card| ≤
      ((U : ℝ) ^ j + (Fintype.card Γ : ℝ) ^ j) * (exceptional Γ S f).card := by
  let d (k : κ) := ((fibre S f k).card : ℝ) ^ j - (Fintype.card Γ : ℝ) ^ j
  have he : ∑ k ∈ exceptional Γ S f, d k = ∑ k ∈ S.image f, d k := by
    apply sum_subset (filter_subset _ _)
    intro k hk hn
    have hr : regularFibre Γ f k := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hk,h⟩)
    simp [d, hr.card hS hk]
  have hd (k : κ) : |d k| ≤ (U : ℝ) ^ j + (Fintype.card Γ : ℝ) ^ j := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    exact add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hu.card S k)) _) le_rfl
  calc
    _ = |∑ k ∈ S.image f, d k| := by
      simp only [d, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]
    _ = |∑ k ∈ exceptional Γ S f, d k| := by rw [he]
    _ ≤ ∑ _k ∈ exceptional Γ S f, ((U : ℝ) ^ j + (Fintype.card Γ : ℝ) ^ j) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hd k)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end BeyondBox.SpecializationFields
