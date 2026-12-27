module

public import BeyondBox.Slicing.Higher

/-!
# Bounded integer projection rows from component and fibre data
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.Slicing
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Projection

variable {ι L : Type*} [Fintype ι] [Field L] {p a n d : ℕ}

def test (x : ι → L) : MvPolynomial (Fin (Fintype.card ι)) L :=
  ∑ i, C (x i) * X (Fintype.equivFin ι i)

theorem test_degree (x : ι → L) : (test x).totalDegree ≤ 1 := by
  unfold test
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi]
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_mul _ _).trans ?_) ih
    rw [totalDegree_C,totalDegree_X,zero_add]

theorem test_ne {x : ι → L} (hx : x ≠ 0) : test x ≠ 0 := by
  intro h
  apply hx
  funext j
  let z (i) : L := if i = Fintype.equivFin ι j then 1 else 0
  have hh := congrArg (eval z) h
  simpa [test,z,mul_ite] using hh

/-- One cap suffices for all rows. Different families of forbidden
points can be used at the different steps. -/
theorem avoid_points [CharP L p] (hp : a < p) (S : Finset (ι → L))
    (h : S.card ≤ a) (hn : ∀ x ∈ S, x ≠ 0) :
    ∃ v : ι → Fin (a+1), ∀ x ∈ S, lin v x ≠ 0 := by
  have hd : ∑ x ∈ S, (test x).totalDegree ≤ a := by
    refine (sum_le_sum (fun x _ => test_degree x)).trans ?_
    simpa using h
  obtain ⟨u,hu⟩ := avoid hp S test (fun x hx => test_ne (hn _ hx)) hd
  refine ⟨u ∘ Fintype.equivFin ι,fun x hx => ?_⟩
  simpa [test,lin,nsmul_eq_mul,mul_comm] using hu x hx

/-- The form of the projective dimension theorem and Bezout used
here. Each proper hyperplane section lowers dimension, and each
successive section has at most d components. -/
structure Sections (V : Set (ι → L)) (h d : ℕ) where
  stratum : ℕ → Set (ι → L) → Prop
  start : stratum h V
  empty : ∀ W, stratum 0 W → W = ∅
  components : ∀ j W, stratum (j+1) W →
    ∃ S : Finset (Set (ι → L)), S.card ≤ d ∧
      (∀ Y ∈ S, ∃ x ∈ Y, x ≠ 0) ∧
      ∀ ℓ : ι → L, (∀ Y ∈ S, ∃ x ∈ Y, ∑ i, ℓ i * x i ≠ 0) →
        stratum j {x ∈ W | ∑ i, ℓ i * x i = 0}

/-- No projective boundary point survives all h rows. -/
theorem finite_rows [CharP L p] (hp : a < p) (ha : d ≤ a)
    {V : Set (ι → L)} (e : Sections V n d) :
    ∃ u : Fin n → ι → Fin (a+1), ∀ x ∈ V, ¬∀ j, lin (u j) x = 0 := by
  suffices step : ∀ j W, e.stratum j W →
      ∃ u : Fin j → ι → Fin (a+1), ∀ x ∈ W, ¬∀ i, lin (u i) x = 0 from
    step n V e.start
  intro j
  induction j with
  | zero =>
    intro W hW
    refine ⟨Fin.elim0,?_⟩
    rw [e.empty _ hW]
    simp
  | succ j ih =>
    intro W hW
    obtain ⟨S,hS,hY,hcut⟩ := e.components j W hW
    choose f hf hn using fun y : S => hY y.val y.property
    have hb : (univ.image f).card ≤ a :=
      card_image_le.trans (by simpa using hS.trans ha)
    obtain ⟨v,hv⟩ := avoid_points hp (univ.image f) hb (by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact hn y)
    have hstep := hcut (fun i => ((v i).val : L)) (by
      intro Y h
      let y : S := ⟨Y,h⟩
      have hy := hv (f y) (mem_image_of_mem f (mem_univ y))
      exact ⟨f y,hf y,by simpa only [lin,nsmul_eq_mul] using hy⟩)
    obtain ⟨u,hu⟩ := ih _ hstep
    refine ⟨Fin.cons v u,fun x hx H => hu x ⟨hx,?_⟩ (fun i => ?_)⟩
    · simpa only [Fin.cons_zero,lin,nsmul_eq_mul] using H 0
    simpa only [Fin.cons_succ] using H i.succ

/-- A final row separates the generic geometric fibre. A prescribed
nonzero vector in the kernel of the previous rows can also be kept
out of its kernel to increase rank on the boundary span. -/
theorem extra_row [CharP L p] (hp : a < p) (ha : d*d+1 ≤ a)
    (S : Finset (ι → L)) (hS : S.card ≤ d) (z : ι → L) :
    ∃ v : ι → Fin (a+1), Set.InjOn (lin (F := L) v) ↑S ∧ (z ≠ 0 → lin v z ≠ 0) := by
  let T := (insert z ((S ×ˢ S).image fun u => u.1 - u.2)).erase 0
  have ht : T.card ≤ a := by
    refine card_erase_le.trans ((card_insert_le _ _).trans ?_)
    refine (Nat.succ_le_succ ?_).trans ha
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul hS hS
  obtain ⟨v,hv⟩ := avoid_points hp T ht (fun _ h => (mem_erase.mp h).1)
  refine ⟨v,?_,fun hn => hv z (mem_erase.mpr ⟨hn,mem_insert_self _ _⟩)⟩
  intro x hx y hy e
  by_contra hne
  apply hv (x-y) (mem_erase.mpr ⟨sub_ne_zero.mpr hne,mem_insert_of_mem
    (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)⟩)
  simpa only [lin,Pi.sub_apply,smul_sub,sum_sub_distrib,sub_eq_zero] using e

end Projection

end BeyondBox.SparseApplications
