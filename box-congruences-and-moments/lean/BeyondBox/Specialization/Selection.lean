module

public import BeyondBox.Specialization.Invert

/-!
# A finite list of selected inequations

Choose one polynomial at each counted site and one separating coordinate
at each unequal pair of the full blocks. This list has quadratic size
even when the closed path test uses many defining equations.
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.Specialization.Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {p : ℕ}

variable {G : Chart K} {s : ∀ i, Widths (D i)} {a : Maps D K p}
  {E : Finset (Digits D)} {k : ℕ} {A B : Type*} [CommRing A] [CommRing B]

abbrev Pairs (s : ∀ i, Widths (D i)) (a : Maps D K p) (i : ι) :=
  {z : (s i).grid × (s i).grid // a i z.1 ≠ a i z.2}

abbrev Slot (s : ∀ i, Widths (D i)) (a : Maps D K p) (E : Finset (Digits D)) :=
  E ⊕ (Σ i, Pairs s a i)

structure Selection (G : Chart K) (s : ∀ i, Widths (D i)) (a : Maps D K p)
    (E : Finset (Digits D)) (k : ℕ) where
  test : E → G.tests k
  coord : ∀ i, Pairs s a i → K i

structure Point (G : Chart K) (D : ι → Type*) (A : Type*) [CommRing A] where
  u : Matrices D K A
  b : Out K A
  c : G.Param → A

def Point.atSite (x : G.Point D A) (v : Digits D) := G.atPoint x.c (value x.u x.b v)

def Point.Closed (x : G.Point D A) (E : Finset (Digits D)) : Prop :=
  ∀ v ∈ E, ∀ f ∈ G.eqs, x.atSite v f = 0

def Selection.atSlot (J : G.Selection s a E k) (x : G.Point D A) : Slot s a E → A
  | .inl v => x.atSite v (J.test v)
  | .inr ⟨i,z⟩ => x.u i z.val.1 (J.coord i z) - x.u i z.val.2 (J.coord i z)

omit [Fintype ι] [DecidableEq ι] in
theorem selected (h : G.Realizes A s a E k) :
    ∃ (x : G.Point D A) (J : G.Selection s a E k), x.Closed E ∧
      ∀ j, IsUnit (J.atSlot x j) := by
  obtain ⟨u,b,c,hsep,he⟩ := h
  choose test ht hu using fun v : E => (he _ v.property).2
  choose j hj using fun i (z : Pairs s a i) =>
    hsep i _ z.val.1.property _ z.val.2.property z.property
  refine ⟨⟨u,b,c⟩,⟨fun v => ⟨_,ht v⟩,j⟩,fun v hv => (he v hv).1,?_⟩
  rintro (v|⟨i,z⟩)
  · exact hu v
  · exact hj i z

omit [Fintype ι] [DecidableEq ι] in
theorem Selection.finish (J : G.Selection s a E k) (x : G.Point D A)
    (hx : x.Closed E) (h : ∀ j, IsUnit (J.atSlot x j)) :
    G.Realizes A s a E k := by
  refine ⟨x.u,x.b,x.c,?_,?_⟩
  · intro i v hv w hw hne
    let z : Pairs s a i := ⟨(⟨v,hv⟩,⟨w,hw⟩),hne⟩
    exact ⟨J.coord i z,h (.inr ⟨i,z⟩)⟩
  · intro v hv
    let z : E := ⟨v,hv⟩
    exact ⟨hx v hv,_,(J.test z).property,h (.inl z)⟩

theorem slot_card (hs : E ⊆ productGrid s) (a : Maps D K p) :
    Fintype.card (Slot s a E) ≤ (1 + Fintype.card ι) * (productGrid s).card^2 := by
  let M := (productGrid s).card
  have hM : 1 ≤ M := Nat.one_le_cast (α := ℝ) |>.mp (volume_pos s)
  have he : E.card ≤ M^2 := (card_le_card hs).trans (Nat.le_self_pow (by decide) M)
  have hp (i : ι) : Fintype.card (Pairs s a i) ≤ M^2 := by
    have hl : (s i).grid.card ≤ M := Nat.cast_le (α := ℝ) |>.mp (part_le s i)
    refine (Fintype.card_le_of_injective _ Subtype.val_injective).trans ?_
    rw [Fintype.card_prod,Fintype.card_coe,sq]
    exact Nat.mul_le_mul hl hl
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe,add_mul,one_mul]
  exact Nat.add_le_add he ((sum_le_sum (fun i _ => hp i)).trans_eq (by
    rw [sum_const,card_univ,smul_eq_mul]))

end BeyondBox.Specialization.Chart
