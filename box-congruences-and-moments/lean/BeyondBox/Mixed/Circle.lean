module

public import BeyondBox.Mixed.Count

/-!
# Translated circles, including the split case
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Sparse BeyondBox.Curves
open scoped Classical

namespace BeyondBox.Mixed

variable {p d k : ℕ} [Fact p.Prime] {t : ZMod p} {f : Polynomial (ZMod p)}
  {D : Type*} [Fintype D] [DecidableEq D] {ε A C : ℝ}

def quadratic (p : ℕ) : Polynomial (ZMod p) := X^2 - Polynomial.C (-1)

theorem squarefree_quadratic (hp : 2 < p) : Squarefree (quadratic p) := by
  rw [quadratic,← PerfectField.separable_iff_squarefree,
    X_pow_sub_C_separable_iff (by decide) (neg_ne_zero.mpr one_ne_zero)]
  exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp
    ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)

theorem circle_identity (hp : 2 < p) (z : Fin 2 → ZMod p) :
    geometric (quadratic p) z = algebraMap (ZMod p) (Closure p) (z 0 ^ 2 + z 1 ^ 2) := by
  obtain ⟨e⟩ := roots (L := Closure p) (squarefree_quadratic hp) (natDegree_X_pow_sub_C _)
  have hs (i : Fin 2) : values e i ^ 2 = -1 := by
    have h := (Polynomial.mem_rootSet.mp (e i).property).2
    rw [eq_neg_iff_add_eq_zero]
    simpa [quadratic,values] using h
  have hn : values e 0 ≠ values e 1 :=
    fun h => zero_ne_one (e.injective (Subtype.ext h))
  have he : values e 0 = - values e 1 := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((hs 0).trans (hs 1).symm)).resolve_left hn
  rw [geometric_eq e,norm,Fin.prod_univ_two]
  simp [Fin.sum_univ_two,he]
  linear_combination -(algebraMap (ZMod p) (Closure p) (z 1))^2 * hs 1

def shifted (S : Fin 2 → Finset (ZMod p)) (c : Fin 2 → ZMod p) :=
  (box S).image (fun x => x + -c)

theorem circle (hc : Estimate D 2 k ε A) (hA : 0 ≤ A) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hp : 2 < p) (ht : t ≠ 0) (S : Fin 2 → Finset (ZMod p))
    (hs : ∀ i, (S i).Nonempty) (c : Fin 2 → ZMod p)
    (h : Enclosure (One D) (K := One (Fin 2)) (fun _ => shifted S c) (fun _ => C))
    (E : Finset (Fin 2 → ZMod p)) (hE : E ⊆ box S)
    (hx : ∀ x ∈ E, (x 0 - c 0)^2 + (x 1 - c 1)^2 = t) :
    (E.card : ℝ) ≤ (A * overhead (One D) (fun _ => C) ε) * ((box S).card : ℝ)^ε *
      ∏ i, max 1 ((S i).card / (p : ℝ)^price 2) := by
  have hi : Function.Injective (fun x : Fin 2 → ZMod p => x + -c) := add_left_injective _
  have hne : (shifted S c).Nonempty := (Fintype.piFinset_nonempty.mpr hs).image _
  have hb := set hc hA he hC (squarefree_quadratic hp) (natDegree_X_pow_sub_C _) ht
    _ hne h (E.image (fun x => x + -c)) (image_subset_image hE) (by
      intro z hz
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
      rw [circle_identity hp,← hx x hx']
      simp [sub_eq_add_neg])
  rw [shifted,card_image_of_injective _ hi,card_image_of_injective _ hi,phi_image _ _ hi.injOn,
    show phi (box S) (fun x => x + -c) (price 2) = _ from
      (phi_translate (box S) id (-c) (price 2)).trans (Pivots.cartesian S _ hs)] at hb
  exact hb

end BeyondBox.Mixed
