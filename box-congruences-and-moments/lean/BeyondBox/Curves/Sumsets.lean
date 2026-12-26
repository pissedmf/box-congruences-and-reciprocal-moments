module

public import BeyondBox.Grid.Weighted
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Linear observations of sumsets

Use a representative of each measured sum. Recording the measured
value of the added site makes the translation injective, including
when the observation has a large kernel.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Curves

open scoped Pointwise

variable {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]

theorem growth {S : Finset G} (hs : S.Nonempty) {K : ℝ}
    (hk : ((S+S).card : ℝ) ≤ K * S.card) (e : ℕ) :
    ((e • S).card : ℝ) ≤ K^e * S.card := by
  have ht := (NNRat.cast_le (K := ℝ)).mpr (pluennecke_ruzsa_inequality_nsmul_add hs S e)
  simp only [NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div,NNRat.cast_natCast] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)).mpr hk) _) (Nat.cast_nonneg _))

theorem pack (S T : Finset G) (l : G →+ H) :
    S.card * (T.image l).card ≤ (T+S).card * (S.image l).card := by
  choose! y hy he using fun z (hz : z ∈ T.image l) => mem_image.mp hz
  rw [← card_product,← card_product]
  apply card_le_card_of_injOn (fun (x,z) => (y z + x,l x))
  · rintro ⟨x,z⟩ hx
    obtain ⟨hx,hz⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨add_mem_add (hy z hz) hx,mem_image_of_mem l hx⟩
  · rintro ⟨x,z⟩ hx ⟨x',z'⟩ hx' e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    have h₃ := congrArg l h₁
    rw [map_add,map_add,he z (mem_product.mp hx).2,he z' (mem_product.mp hx').2,h₂] at h₃
    have ee := add_right_cancel h₃
    rw [ee] at h₁
    exact Prod.ext (add_left_cancel h₁) ee

theorem measured_growth {S : Finset G} (hs : S.Nonempty) {K : ℝ}
    (hk : ((S+S).card : ℝ) ≤ K * S.card) (l : G →+ H) (e : ℕ) :
    ((e • S.image l).card : ℝ) ≤ K^(e+1) * (S.image l).card := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hs.card_pos)
  have h := growth hs hk (e+1)
  rw [succ_nsmul] at h
  rw [← image_nsmul]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (α := ℝ) (S.image l).card)).trans_eq (by ring))
  exact_mod_cast pack S (e • S) l

theorem sum_observed {α : Type*} {v : α → H} {S : Finset H} (hv : ∀ x, v x ∈ S)
    {e : ℕ} (y : Fin e → α) : ∑ i, v (y i) ∈ e • S :=
  mem_nsmul.mpr ⟨fun i => ⟨v (y i),hv _⟩,List.sum_ofFn⟩

end BeyondBox.Curves
