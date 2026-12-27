module

public import BeyondBox.SparseApplications.Amplify
public import BeyondBox.SparseApplications.Curve

/-!
# A weighted curve bound from the comparison on copied blocks
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Weighted

open scoped Pointwise

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {B K : ℝ} {Γ : Finset (ι → ℕ)}
  {p n k r d : ℕ} [Fact p.Prime] {F : Equations ι p} {P : ι → Poly p}
  {z : α → ι → ZMod p} {c : ι → ZMod p}
  {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G} {l : G →+ ZMod p}

theorem labels [Nonempty ι] (C : CurveData F d r)
    (hP : Geometric.OnePlace (geometricPoints F) P)
    (hw : Path.Window Γ) (hf : ∀ Q ∈ F, BoxMoments.Grid.Supported Γ Q)
    (hz : ∀ a, Root F (z a)) (he : (polynomial c P).natDegree = n+1)
    (ht : TupleBound Γ k (n+1) z B) (hm : BeyondBox.Grid.Mass z B)
    (hb : 0 ≤ B) (hK : 0 ≤ K) (hs : S.Nonempty)
    (hd : ((S+S).card : ℝ) ≤ K * S.card) (hv : ∀ a, form c (z a) ∈ S.image l) :
    (Fintype.card α : ℝ) ≤ expense n k (Fintype.card ι) r K *
      (B * Curves.root (n+1) (S.image l).card) := by
  let _ : DecidableEq (ι → Closure p) := Classical.typeDecidableEq _
  let X := univ.filter fun a => geometricPoint (z a) ∉ C.singular
  have hx (a : X) := (mem_filter.mp a.property).2
  obtain ⟨u,hu⟩ := C.parameter hP k (z ∘ (Subtype.val : X → α)) (fun _ => hz _) hx
  have hsl := slices hw hf hu hP.1.1 (ht.restrict _ Subtype.val_injective) c
  have hm' : BeyondBox.Grid.Mass (z ∘ (Subtype.val : X → α)) B :=
    mass_of_imp hm hb _ Subtype.val_injective (fun _ _ e => e)
  have hgood := retained hu he hsl hm' hb hK hs hd (fun _ => hv _)
  rw [Fintype.card_coe] at hgood
  have hgeom : BeyondBox.Grid.Mass (geometricPoint ∘ z) B :=
    mass_of_imp hm hb id Function.injective_id (fun _ _ e => geometric_injective e)
  have hbad : ((univ \ X).card : ℝ) ≤ (r : ℝ) * B := by
    refine (count_by_targets _ (geometricPoint ∘ z) C.singular ?_ hb ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr C.finite) hb)
    · intro a ha
      by_contra hn
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,hn⟩)
    intro y _
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hgeom y)
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  have hR : 1 ≤ Curves.root (n+1) (S.image l).card :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (hs.image l).card_pos) (by positivity)
  have hh := hbad.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hb hR) (Nat.cast_nonneg _))
  have hcard := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ,add_comm] at hcard
  rw [← hcard,Nat.cast_add]
  simpa only [expense,Nat.cast_zero,add_zero,add_mul] using add_le_add hgood hh

end Weighted

end BeyondBox.SparseApplications
