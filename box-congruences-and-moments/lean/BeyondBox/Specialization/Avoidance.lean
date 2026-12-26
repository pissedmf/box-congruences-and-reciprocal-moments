module

public import BeyondBox.Specialization.Projection

/-!
# Choosing one point good for all tests

The component is selected by a certificate involving only a bounded
number of inequations. The individual proper projections are then
avoided simultaneously on an integer grid.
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

theorem bounded_of_map (g : A →+* B) (hi : Function.Injective g)
    {u : A} {M t : ℕ} (h : BoundedValue M t (g u)) : BoundedValue M t u := by
  obtain ⟨P,hp,h₁,h₂⟩ := h
  refine ⟨P,hi ?_,h₁,h₂⟩
  have he : g.comp (Int.castRingHom A) = Int.castRingHom B := by ext; simp
  rw [hom_eval₂,he,hp,map_zero]

namespace Projection

variable {Y : G.Projection D E} {J : G.Selection s a E k} {M n t e : ℕ}

omit [DecidableEq ι] in
theorem avoid (h : Y.Images J t) (hh : t * Fintype.card (Slot s a E) < M^3)
    {C : Y.covers} (hc : ∀ j, ∃ y ∈ C.val, J.atSlot y j ≠ 0) :
    ∃ x ∈ C.val, Y.Low M C x ∧ ∀ j, J.atSlot x j ≠ 0 := by
  choose P hp hd hv using fun j => h C j (hc j)
  have hlu : ∑ j, (P j).totalDegree < M^3 := by
    refine (sum_le_card_nsmul univ _ t (fun j _ => hd j)).trans_lt ?_
    rwa [smul_eq_mul,card_univ,mul_comm]
  obtain ⟨z,hz⟩ := Grid.avoid_all univ P (fun j _ => hp j) hlu
  obtain ⟨x,hx,he⟩ := Y.onto C (fun i => ((z i).val : Omega))
  refine ⟨x,hx,⟨z,he⟩,fun j hj => ?_⟩
  have hb := hv j x hx hj
  rw [he] at hb
  exact hz j (mem_univ _) hb

theorem descend {x : G.Point D Omega} (hx : x.Closed E) (h : x.Coordinates M n e)
    (hv : ∀ j, BoundedValue M t (J.atSlot x j))
    (hm : M = (productGrid s).card) : J.Presented n e t := by
  subst M
  obtain ⟨f,N,hN,hN',hf,hd,hd',hh,y,g,hi,rfl⟩ := h
  refine ⟨f,N,hN,hN',hf,hd,hd',hh,y,?_,?_⟩
  · intro v he q hq
    apply hi
    rw [← Point.atSite_map,hx v he q hq,map_zero]
  · intro j
    have hh' := hv j
    rw [Selection.atSlot_map] at hh'
    exact bounded_of_map g hi hh'

theorem realize [Fact p.Prime] {b : ℕ} (hp : (productGrid s).card^b < p)
    (hs : E ⊆ productGrid s)
    (hM : e + t * (1 + Fintype.card ι) < (productGrid s).card)
    (hc : Y.Certificate J (productGrid s).card b)
    (h : Y.Images J t) (hu : Y.Heights (productGrid s).card n e)
    (hv : Y.ValuesBounded J (productGrid s).card t)
    (x : G.Point D (ZMod p)) (hx : x.Closed E) (hw : ∀ j, IsUnit (J.atSlot x j)) :
    G.Small s a E k n e := by
  obtain ⟨C,hC⟩ := permissible hp hc x hx hw
  let M := (productGrid s).card
  have hm : 0 < M := Nat.zero_lt_of_lt hM
  have hr : t * Fintype.card (Slot s a E) < M^3 := by
    calc
      _ ≤ t * ((1 + Fintype.card ι) * M^2) := Nat.mul_le_mul_left _ (slot_card hs a)
      _ = t * (1 + Fintype.card ι) * M^2 := (mul_assoc _ _ _).symm
      _ < M * M^2 := Nat.mul_lt_mul_of_pos_right
        ((Nat.le_add_left _ e).trans_lt hM) (by positivity)
      _ = M^3 := by ring
  obtain ⟨y,hy,hl,hn⟩ := avoid h hr hC
  have hy' := (Y.complete y).mpr ⟨C.val,C.property,hy⟩
  exact J.small hs hM.le (descend hy' (hu C y hy hl)
    (fun j => hv C y hy hl j (hn j)) rfl)

end Projection

end BeyondBox.Specialization.Chart
