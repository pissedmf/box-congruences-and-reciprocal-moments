module

public import BeyondBox.SquareAlgebra.Cubic
public import BeyondBox.SquareSieve.Sieve
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators

/-!
# Size of the singular locus and its residue lifts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra Polynomial

theorem cover_size {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {m n : ℕ} (hs : s.card ≤ m) (ht : ∀ a ∈ s, (t a).card ≤ n) :
    (s.biUnion t).card ≤ m * n := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ s, n := sum_le_sum ht
    _ = s.card * n := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hs

variable {p : ℕ} [Fact p.Prime]

def quadRoots (d c : ZMod p) : Finset (ZMod p) :=
  univ.filter fun u => u ^ 2 + 15 * u * d + c * d ^ 2 = 0

theorem quadRoots_card (d c : ZMod p) : (quadRoots d c).card ≤ 2 := by
  let g : (ZMod p)[X] := C 1 * X ^ 2 + C (15 * d) * X + C (c * d ^ 2)
  have hd : g.natDegree = 2 := natDegree_quadratic (by exact one_ne_zero)
  have hg : g ≠ 0 := fun he => by simp [he] at hd
  refine (card_le_degree_of_subset_roots (p := g) ?_).trans hd.le
  intro u hu
  apply (mem_roots hg).mpr
  have he := (mem_filter.mp hu).2
  rw [IsRoot]
  simp [g]
  rw [← he]
  ring

def binaryBad (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  ({0} ×ˢ univ) ∪ univ.biUnion (fun d : ZMod p =>
    {d} ×ˢ (quadRoots d 25 ∪ quadRoots d 57))

theorem mem_binaryBad {d u : ZMod p} (h : d * J d u = 0) : (d,u) ∈ binaryBad p := by
  rcases mul_eq_zero.mp h with hd | hJ
  · exact mem_union_left _ (by simp [hd])
  · refine mem_union_right _ (mem_biUnion.mpr ⟨d, mem_univ d, ?_⟩)
    refine mem_product.mpr ⟨mem_singleton.mpr rfl, ?_⟩
    rcases mul_eq_zero.mp hJ with h₁ | h₂
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h₁⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h₂⟩)

theorem binaryBad_card : (binaryBad p).card ≤ 5 * p := by
  unfold binaryBad
  refine (card_union_le _ _).trans ?_
  have hu : (univ : Finset (ZMod p)).card ≤ p := by rw [card_univ, ZMod.card]
  have ht (d : ZMod p) (_ : d ∈ univ) :
      ({d} ×ˢ (quadRoots d 25 ∪ quadRoots d 57)).card ≤ 4 := by
    rw [card_product, card_singleton, one_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (quadRoots_card d 25) (quadRoots_card d 57))
  have hfirst : (({0} : Finset (ZMod p)) ×ˢ (univ : Finset (ZMod p))).card ≤ p := by
    rw [card_product, card_singleton, one_mul]
    exact hu
  refine (Nat.add_le_add hfirst (cover_size univ _ hu ht)).trans ?_
  omega

def singular (p : ℕ) [Fact p.Prime] : Finset (Residue p) :=
  (binaryBad p).biUnion fun y =>
    (univ.filter fun v => R y.1 y.2 v = 0).image (fun v => (y.1, y.2, v))

theorem mem_singular {d u v : ZMod p} (h : d * J d u = 0) (hr : R d u v = 0) :
    (d,u,v) ∈ singular p :=
  mem_biUnion.mpr ⟨(d,u), mem_binaryBad h, mem_image.mpr
    ⟨v, mem_filter.mpr ⟨mem_univ _, hr⟩, rfl⟩⟩

theorem singular_card (hp : 5 ≤ p) : (singular p).card ≤ 15 * p := by
  rw [show 15 * p = 5 * p * 3 by ring]
  unfold singular
  refine cover_size _ _ (binaryBad_card (p := p)) ?_
  intro y _
  exact card_image_le.trans (roots_card_field y.1 y.2 (three_ne_zero hp) _
    fun _ hx => (mem_filter.mp hx).2)

def lifts (z : ZMod p) : Finset (ZMod (p ^ 2)) :=
  univ.image fun t => (z.val : ZMod (p ^ 2)) + step p t

theorem mem_lifts (x : ZMod (p ^ 2)) : x ∈ lifts (reduce p x) := by
  obtain ⟨t, ht⟩ := exists_add_step (reduce_val (reduce p x)).symm
  exact mem_image.mpr ⟨t, mem_univ _, ht⟩

theorem lifts_card (z : ZMod p) : (lifts z).card ≤ p :=
  card_image_le.trans (by rw [card_univ, ZMod.card])

def singularLifts (p : ℕ) [Fact p.Prime] : Finset (Residue (p ^ 2)) :=
  (singular p).biUnion fun z => lifts z.1 ×ˢ lifts z.2.1 ×ˢ lifts z.2.2

theorem singularLifts_card (hp : 5 ≤ p) : (singularLifts p).card ≤ 15 * p ^ 4 := by
  rw [show 15 * p ^ 4 = 15 * p * (p * (p * p)) by ring]
  unfold singularLifts
  refine cover_size _ _ (singular_card hp) ?_
  intro z _
  rw [card_product, card_product]
  exact Nat.mul_le_mul (lifts_card _) (Nat.mul_le_mul (lifts_card _) (lifts_card _))

theorem int_lifts (x : ℤ) : (x : ZMod (p ^ 2)) ∈ lifts (x : ZMod p) := by
  simpa only [map_intCast] using mem_lifts (p := p) (x : ZMod (p ^ 2))

end BeyondBox.SquareSieve
