module

public import BeyondBox.ArithmeticChart.Levels
public import BeyondBox.Mixed.Circle

/-!
# Norm levels on invertible affine images of boxes
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase BeyondBox.Curves
open scoped Classical

namespace BeyondBox.ArithmeticChart


open scoped Pointwise

variable {U : Type*} [Fintype U] [DecidableEq U] {d p : ℕ} [Fact p.Prime]
  {pairs : Datum → Prop} {K C ε : ℝ}

theorem affine_doubling (S : Fin d → Finset (ZMod p))
    (e : (Fin d → ZMod p) ≃+ (Fin d → ZMod p)) (b : Fin d → ZMod p)
    (h : ∀ i, ((S i + S i).card : ℝ) ≤ K * (S i).card) :
    Doubling ((box S).image (fun x => e x + b)) (K ^ d) := by
  let f := fun x => e x + b
  have hi : Function.Injective f := (add_left_injective _).comp e.injective
  have hs : (box S).image f + (box S).image f ⊆
      (box fun i => S i + S i).image (fun x => e x + (b+b)) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨x+y,?_,?_⟩
    · exact Fintype.mem_piFinset.mpr fun i => Finset.mem_add.mpr
        ⟨_,Fintype.mem_piFinset.mp hx' i,_,Fintype.mem_piFinset.mp hy' i,rfl⟩
    · unfold f
      rw [map_add,add_add_add_comm]
  apply to_doubling
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)) ?_
  rw [card_image_of_injective _ hi,card_box,card_box,Nat.cast_prod,Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem affine_norm (hd : 0 < d) (hV : Truncated pairs)
    (hm : (mixed hd).Realizations pairs (Mixed.One U) d) (he : 0 < ε) (hc : 0 ≤ C)
    (h : ProgressionCover (Mixed.One U) (Mixed.One (Fin d)) (fun _ => C) (K ^ d)) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p))
      (t : ZMod p), Squarefree f → f.natDegree = d → t ≠ 0 →
      ∀ (S : Fin d → Finset (ZMod p)), (∀ i, (S i).Nonempty) →
      (∀ i, ((S i + S i).card : ℝ) ≤ K * (S i).card) →
      ∀ (e : (Fin d → ZMod p) ≃+ (Fin d → ZMod p)) (b : Fin d → ZMod p)
        (E : Finset (Fin d → ZMod p)), E ⊆ box S →
      (∀ x ∈ E, Mixed.geometric f (e x+b) = algebraMap (ZMod p) (Closure p) t) →
      (E.card : ℝ) ≤ B * ((box S).card : ℝ)^ε *
        ∏ i, max 1 ((S i).card / (p : ℝ)^Mixed.price d) := by
  obtain ⟨B,hB⟩ := norm_set hd hV hm he hc h
  refine ⟨B,?_⟩
  intro p hp f t hs hf ht S hn hS e b E hE hx
  have hi : Function.Injective (fun x => e x + b) := (add_left_injective _).comp e.injective
  have hq := hB p f t hs hf ht ((box S).image (fun x => e x + b)) ((Fintype.piFinset_nonempty.mpr hn).image _)
    (affine_doubling S e b hS) (E.image (fun x => e x + b)) (image_subset_image hE) (by
      intro z hz
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
      exact hx x hx')
  rwa [card_image_of_injective _ hi,card_image_of_injective _ hi,phi_image _ _ hi.injOn,
    Pivots.affine S _ e b hn] at hq

end BeyondBox.ArithmeticChart
