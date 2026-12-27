module

public import BeyondBox.GranvilleCount.Residues
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Logic.Equiv.Prod

/-!
# Counting fractions and lifting every class uniformly
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleCount

variable {G H K : Type*} [Fintype G] [Fintype H] [Fintype K]

/-- Uniform probability on a finite set of residues. -/
def fraction (s : Finset G) : ℝ := (s.card:ℝ) / Fintype.card G

theorem fraction_nonneg (s : Finset G) : 0 ≤ fraction s := by
  unfold fraction
  positivity

theorem fraction_mono {s t : Finset G} (h : s ⊆ t) : fraction s ≤ fraction t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (Nat.cast_nonneg _)

theorem fraction_univ [Nonempty G] : fraction (univ : Finset G) = 1 := by
  rw [fraction, card_univ, div_self (by positivity)]

theorem fraction_crt (e : K ≃ G × H) {s : Finset K} {t : Finset G} {u : Finset H}
    (he : ∀ x, x ∈ s ↔ (e x).1 ∈ t ∧ (e x).2 ∈ u) : fraction s = fraction t * fraction u := by
  have h : s.card = (t ×ˢ u).card := by
    refine card_bij (fun x _ ↦ e x) (fun x hx ↦ mem_product.mpr ((he x).mp hx))
      (fun _ _ _ _ h ↦ e.injective h) ?_
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x, (he x).mpr (mem_product.mp hy), rfl⟩
  rw [fraction, h, card_product, Fintype.card_congr e, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_mul, fraction, fraction, div_mul_div_comm]

variable [AddCommGroup G] [AddCommGroup H]

/-- A constructive uniform-fiber calculation. Send a pair consisting of the
original point and an arbitrary target to its projection and the original
point translated into the arbitrary target fiber. -/
theorem card_projection (f : G →+ H) (hf : Function.Surjective f)
    {s : Finset G} {t : Finset H} (h : ∀ x, x ∈ s ↔ f x ∈ t) :
    s.card * Fintype.card H = t.card * Fintype.card G := by
  choose g hg using hf
  have hh : (s ×ˢ (univ : Finset H)).card = (t ×ˢ (univ : Finset G)).card := by
    refine card_bij' (fun z _ ↦ (f z.1, z.1 - g (f z.1) + g z.2))
      (fun z _ ↦ (z.2 - g (f z.2) + g z.1, f z.2)) ?_ ?_ ?_ ?_
    · intro z hz
      exact mem_product.mpr ⟨(h _).mp (mem_product.mp hz).1,mem_univ _⟩
    · intro z hz
      refine mem_product.mpr ⟨(h _).mpr ?_,mem_univ _⟩
      simpa only [map_add,map_sub,hg,sub_self,zero_add] using (mem_product.mp hz).1
    · intro z _
      simp only [map_add,map_sub,hg,sub_self,zero_add,add_sub_cancel_right,
        sub_add_cancel,Prod.mk.eta]
    · intro z _
      simp only [map_add,map_sub,hg,sub_self,zero_add,add_sub_cancel_right,
        sub_add_cancel,Prod.mk.eta]
  simpa only [card_product,card_univ] using hh

theorem fraction_projection (f : G →+ H) (hf : Function.Surjective f)
    {s : Finset G} {t : Finset H} (h : ∀ x, x ∈ s ↔ f x ∈ t) :
    fraction s = fraction t := by
  rw [fraction, fraction, div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast card_projection f hf h

end BeyondBox.GranvilleCount
