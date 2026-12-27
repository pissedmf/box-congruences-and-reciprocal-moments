module

public import BeyondBox.StructuredEnergy.RootChoice
public import BeyondBox.StructuredEnergy.Rows

/-!
# The reduction from leading-coefficient collisions to mixed multiplicative energy
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
  {e d n : ℕ} {D U A B : Finset K} {L : K → K} {M R : ℝ}

/-- A direct comparison with a single mixed energy. -/
theorem aux_le_mixed (he : 0 < e) (hD : 0 ∉ D) (hu : U.card ≤ n)
    (hL : ∀ y ∈ U, L y ≠ 0) (hd : ∀ t, (fibre U L t).card ≤ d)
    (hm : Mixed D n M) :
    (aux e L D U : ℝ) ≤ (d * (e:ℝ)) ^ 2 * e * M := by
  obtain ⟨c,r,hr,hc⟩ := root_choice e L
  let W := U.image r
  have hW : 0 ∉ W := by
    intro h
    obtain ⟨y,_,hy⟩ := mem_image.mp h
    exact (hr y).1 hy
  let h : K × K → K × K := fun x => (x.1, r x.2)
  let s : K × K → K := fun x => x.1 * x.2
  let g : K → K := fun x => x ^ e
  have hs : ∀ x ∈ D ×ˢ U, h x ∈ D ×ˢ W := by
    intro x hx
    obtain ⟨hxD,hxU⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨hxD, mem_image_of_mem _ hxU⟩
  have ht : ∀ t, (fibre (D ×ˢ U) h t).card ≤ d * e := by
    intro t
    apply le_trans _ (chosen_fibre he hL hd hr hc t.2)
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro x hx
      obtain ⟨hx,hxt⟩ := mem_fibre.mp hx
      exact mem_fibre.mpr ⟨(mem_product.mp hx).2, congrArg Prod.snd hxt⟩
    · intro x hx y hy hxy
      have hh := congrArg Prod.fst ((mem_fibre.mp hx).2.trans (mem_fibre.mp hy).2.symm)
      exact Prod.ext hh hxy
  have hi : aux e L D U ≤ (collisions (D ×ˢ U) (fun x => g (s (h x)))).card := by
    apply card_le_card
    rintro ⟨x,y⟩ hxy
    obtain ⟨⟨hx,hy⟩,heq⟩ := mem_collisions.mp hxy
    refine mem_collisions.mpr ⟨⟨hx,hy⟩,?_⟩
    have hx₀ : x.1 ≠ 0 := fun he' => hD (he' ▸ (mem_product.mp hx).1)
    have hy₀ : y.1 ≠ 0 := fun he' => hD (he' ▸ (mem_product.mp hy).1)
    have hxy' := hc _ _ _ _ hx₀ hy₀ heq
    have hn : c y.2 ≠ 0 := by
      intro hz
      exact hL _ (mem_product.mp hy).2 (by rw [(hr _).2, hz, mul_zero])
    change x.1 ^ e * L x.2 = y.1 ^ e * L y.2 at heq
    rw [(hr _).2, (hr y.2).2, hxy', ← mul_assoc, ← mul_assoc] at heq
    change (x.1 * r x.2) ^ e = (y.1 * r y.2) ^ e
    rw [mul_pow, mul_pow]
    exact mul_right_cancel₀ hn heq
  have haux := hi.trans (collisions_domain hs ht (fun x => g (s x)))
  have hcv := collisions_values (D ×ˢ W) s g (power_fibre he _)
  have heq : (collisions (D ×ˢ W) s).card = D.mulEnergy W := by
    rw [mulEnergy_eq_card_filter]
    rfl
  rw [heq] at hcv
  have hfi := haux.trans (Nat.mul_le_mul_left _ hcv)
  rw [← mul_assoc] at hfi
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm W hW (card_image_le.trans hu))
    (show 0 ≤ (d * (e:ℝ)) ^ 2 * e by positivity))
  exact_mod_cast hfi

/-- The row sum in the variable-leading-coefficient case. -/
theorem variable_mixed {f : K → K → K} {P : K[X]}
    (hr : Regular A B U f d e) (ha : A.card ≤ n) (hb : B.card ≤ n) (hR : 0 ≤ R)
    (he : 0 < e) (hP : 0 < P.natDegree) (hPd : P.natDegree ≤ d)
    (hnz : ∀ y ∈ U, P.eval y ≠ 0)
    (hc : ∀ y ∈ U, ∀ z ∈ U, Cover (row A f y z) e (P.eval y) (P.eval z) R)
    (hm : Mixed (diff A) n M) :
    ((outputs A B f).card : ℝ) ≤ ((d:ℝ)^2 + 2*d*e + e + R)*n^2 +
      e * ((d * (e:ℝ)) ^ 2 * e * M) := by
  apply (variable_rows (L := fun y => P.eval y) hr ha hb hR hc).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (aux_le_mixed (L := fun y => P.eval y) he (by simp [diff])
      ((card_le_card hr.sub).trans hb) hnz
      (fun t => (polynomial_fibre hP U t).trans hPd) hm) (by positivity))

end BeyondBox.StructuredEnergy
