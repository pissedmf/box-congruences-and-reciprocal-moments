module

public import BeyondBox.StructuredEnergy.Collision

/-!
# Ratio multiplicities and the two mixed-energy identities
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K] {D E : Finset K}

def ratioSet (D E : Finset K) (a : K) :=
  (D ×ˢ E).filter fun w => w.2 = a * w.1

theorem ratio_inverse (hD : 0 ∉ D) :
    D.card ≤ ((D ×ˢ D⁻¹).filter fun w => w.1 * w.2 = 1).card := by
  refine card_le_card_of_injOn (fun x => (x,x⁻¹)) ?_ (fun _ _ _ _ h => congrArg Prod.fst h)
  intro x hx
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,inv_mem_inv hx⟩,
    mul_inv_cancel₀ (fun h => hD (h ▸ hx))⟩

private def swapSeconds : ((K × K) × K × K) ≃ ((K × K) × K × K) where
  toFun w := ((w.1.1,w.2.2),(w.2.1,w.1.2))
  invFun w := ((w.1.1,w.2.2),(w.2.1,w.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem ratio_squares (hD : 0 ∉ D) (E T : Finset K) :
    ∑ a ∈ T, (ratioSet D E a).card ^ 2 ≤ D.mulEnergy E := by
  let f := fun w : K × K => w.2 / w.1
  have hF (a : K) : ratioSet D E a = fibre (D ×ˢ E) f a := by
    apply filter_congr
    intro w hw
    have hn : w.1 ≠ 0 := fun h => hD (h ▸ (mem_product.mp hw).1)
    exact (div_eq_iff hn).symm
  simp_rw [hF]
  let W := T ∪ (D ×ˢ E).image f
  apply (sum_le_sum_of_subset_of_nonneg (show T ⊆ W from subset_union_left)
    (fun _ _ _ => Nat.zero_le _)).trans
  rw [← collisions_eq_sum (f := f) (S := D ×ˢ E) (T := W)
    (fun _ hx => mem_union_right _ (mem_image_of_mem _ hx)), mulEnergy_eq_card_filter]
  apply le_of_eq
  apply card_equiv swapSeconds
  rintro ⟨⟨u,v⟩,⟨x,y⟩⟩
  simp only [mem_collisions, mem_filter, mem_product, f, swapSeconds, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨⟨⟨hu,hv⟩,⟨hx,hy⟩⟩,he⟩
    rw [div_eq_div_iff (fun h => hD (h ▸ hu)) (fun h => hD (h ▸ hx))] at he
    exact ⟨⟨⟨hu,hy⟩,⟨hx,hv⟩⟩,by simpa [mul_comm] using he.symm⟩
  · rintro ⟨⟨⟨hu,hy⟩,⟨hx,hv⟩⟩,he⟩
    refine ⟨⟨⟨hu,hv⟩,⟨hx,hy⟩⟩,?_⟩
    rw [div_eq_div_iff (fun h => hD (h ▸ hu)) (fun h => hD (h ▸ hx))]
    simpa [mul_comm] using he.symm

def slopes (D : Finset K) : Finset K := (D ×ˢ D).image fun w => w.2 / w.1

theorem ratio_dot (hD : 0 ∉ D) (E : Finset K) {W : Finset K} (hW : slopes D ⊆ W) :
    D.mulEnergy E = ∑ a ∈ W, (ratioSet D D a).card * (ratioSet E E a).card := by
  let f := fun w : (K × K) × K × K => w.1.2 / w.1.1
  unfold mulEnergy
  rw [card_eq_sum_card_fiberwise (f := f) (t := W) (fun _ hx =>
    hW (mem_image_of_mem _ (mem_product.mp (mem_filter.mp hx).1).1))]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_product]
  apply card_equiv ((Equiv.refl (K × K)).prodCongr (Equiv.prodComm K K))
  rintro ⟨⟨u,x⟩,⟨v,y⟩⟩
  simp only [mem_filter,mem_product,ratioSet,f,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    Equiv.prodComm_apply,Prod.swap_prod_mk]
  constructor
  · rintro ⟨⟨⟨⟨hu,hx⟩,⟨hv,hy⟩⟩,he⟩,ha⟩
    have hn : u ≠ 0 := fun h => hD (h ▸ hu)
    rw [div_eq_iff hn] at ha
    refine ⟨⟨⟨hu,hx⟩,ha⟩,⟨⟨hy,hv⟩,mul_left_cancel₀ hn ?_⟩⟩
    rw [he,ha]
    ring
  · rintro ⟨⟨⟨hu,hx⟩,ha⟩,⟨⟨hy,hv⟩,he⟩⟩
    have hn : u ≠ 0 := fun h => hD (h ▸ hu)
    exact ⟨⟨⟨⟨hu,hx⟩,⟨hv,hy⟩⟩,by rw [ha,he]; ring⟩,(div_eq_iff hn).mpr ha⟩

theorem ratio_mean (T : Finset K) (hD : 0 ∉ D) (hE : 0 ∉ E) {M : ℝ}
    (h₁ : (D.mulEnergy D : ℝ) ≤ M) (h₂ : (E.mulEnergy E : ℝ) ≤ M) :
    ∑ a ∈ T, ((ratioSet D E a).card : ℝ) ^ 2 ≤ M := by
  have he := Nat.cast_le (α := ℝ) |>.mpr (ratio_squares hD E T)
  rw [ratio_dot hD E (Subset.refl (slopes D))] at he
  have hh₁ := (Nat.cast_le.mpr (ratio_squares hD D (slopes D))).trans h₁
  have hh₂ := (Nat.cast_le.mpr (ratio_squares hE E (slopes D))).trans h₂
  push_cast at he hh₁ hh₂
  have h := sum_le_sum (s := slopes D) fun a _ =>
    show 2 * ((ratioSet D D a).card:ℝ) * (ratioSet E E a).card ≤
        ((ratioSet D D a).card:ℝ)^2 + ((ratioSet E E a).card:ℝ)^2 by
      nlinarith [sq_nonneg ((ratioSet D D a).card - ((ratioSet E E a).card:ℝ))]
  simp only [mul_assoc, ← mul_sum, sum_add_distrib] at h
  linarith

end BeyondBox.StructuredEnergy
