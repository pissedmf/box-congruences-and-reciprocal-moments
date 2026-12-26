module

public import BeyondBox.Specialization.Selection

/-!
# A bounded presentation of one point supplies a small model

Coordinates have a common bounded presentation in a localized order.
The bounds on individual nonzero test values can depend on the test
degree. Combining all those denominators preserves the required bound.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.Specialization.Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {p : ℕ}

variable {G : Chart K} {s : ∀ i, Widths (D i)} {a : Maps D K p}
  {E : Finset (Digits D)} {k : ℕ} {A B : Type*} [CommRing A] [CommRing B]

def Point.postcompose (x : G.Point D A) (h : A →+* B) : G.Point D B :=
  ⟨push h x.u, post h x.b, h ∘ x.c⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem Point.atSite_map (x : G.Point D A) (h : A →+* B) (v : Digits D) (f) :
    (x.postcompose h).atSite v f = h (x.atSite v f) := by
  have he : value (push h x.u) (post h x.b) v = post h (value x.u x.b v) := by
    funext i j
    simp [value,push,post]
  unfold atSite postcompose
  exact (congrArg (fun z => G.atPoint (h ∘ x.c) z f) he).trans (G.at_map _ _ _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem Selection.atSlot_map (J : G.Selection s a E k) (x : G.Point D A)
    (h : A →+* B) (j : Slot s a E) :
    J.atSlot (x.postcompose h) j = h (J.atSlot x j) := by
  rcases j with v|⟨i,z⟩
  · exact x.atSite_map h _ _
  · simp [Selection.atSlot,Point.postcompose,push]

/-- Output of the point-height calculation before inverting the tests. -/
def Selection.Presented (J : G.Selection s a E k) (n e t : ℕ) : Prop :=
  let M := (productGrid s).card
  ∃ (f : ℤ[X]) (N : ℕ), 0 < N ∧ N ≤ M^e ∧ f.Monic ∧ 0 < f.natDegree ∧
    f.natDegree ≤ n ∧ (∀ j < f.natDegree, (f.coeff j).natAbs ≤ M^e) ∧
    ∃ x : G.Point D (Model f N), x.Closed E ∧ ∀ j, BoundedValue M t (J.atSlot x j)

theorem denominator_room (hs : E ⊆ productGrid s) (a : Maps D K p) {t e : ℕ}
    (hm : e + t * (1 + Fintype.card ι) ≤ (productGrid s).card) :
    e + t * (univ : Finset (Slot s a E)).card ≤ (productGrid s).card^3 := by
  let M := (productGrid s).card
  have hM : 1 ≤ M := Nat.one_le_cast (α := ℝ) |>.mp (volume_pos s)
  rw [card_univ]
  calc
    _ ≤ e * M^2 + t * ((1 + Fintype.card ι) * M^2) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ (slot_card hs a))
    _ = (e + t * (1 + Fintype.card ι)) * M^2 := by ring
    _ ≤ M * M^2 := Nat.mul_le_mul_right _ hm
    _ = _ := by change _ = M^3; ring

theorem Selection.small (J : G.Selection s a E k) {n e t : ℕ}
    (hs : E ⊆ productGrid s) (hm : e + t * (1 + Fintype.card ι) ≤ (productGrid s).card)
    (hp : J.Presented n e t) : G.Small s a E k n e := by
  obtain ⟨f,N,hN,hN',hf,hd,hd',hh,x,hx,hb⟩ := hp
  have hM : 1 ≤ (productGrid s).card := Nat.one_le_cast (α := ℝ) |>.mp (volume_pos s)
  obtain ⟨L,hL,hL',g,hg⟩ := invert univ (J.atSlot x) hN hN' hM
    (denominator_room hs a hm) (fun j _ => hb j)
  refine ⟨f,L,hL,hL',hf,hd,hd',hh,J.finish (x.postcompose g) ?_ ?_⟩
  · intro v hv q hq
    rw [Point.atSite_map,hx v hv q hq,map_zero]
  · intro j
    rw [Selection.atSlot_map]
    exact hg _ (mem_univ _)

end BeyondBox.Specialization.Chart
