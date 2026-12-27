module

public import BeyondBox.StructuredEnergy.Lifted
public import BeyondBox.ExpansionReduction.Product

/-!
# The projected hyperbola bound on the full difference set
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

open BeyondBox.ExpansionReduction

private theorem product_cost {K : Type*} [Field K] [DecidableEq K]
    (D : Finset K) (hD : 0 ∉ D) {R : ℝ}
    (h : ∀ t : K, t ≠ 0 →
      ((fibre (D ×ˢ D) (fun w => w.1 * w.2) t).card : ℝ) ≤ R) :
    (D.mulEnergy D : ℝ) ≤ R * (D.card:ℝ)^2 := by
  let S := D ×ˢ D
  let f := fun w : K × K => w.1 * w.2
  have he : D.mulEnergy D = (collisions S f).card := mulEnergy_eq_card_filter _ _
  have hs : ∀ w ∈ S, f w ∈ S.image f := fun _ => mem_image_of_mem _
  have hz : ∀ w ∈ S, f w ≠ 0 := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_product.mp hw
    exact mul_ne_zero (fun h' => hD (h' ▸ h₁)) (fun h' => hD (h' ▸ h₂))
  rw [he, collisions_eq_sum hs, Nat.cast_sum]
  calc
    _ ≤ ∑ t ∈ S.image f, R * ((fibre S f t).card : ℝ) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      rw [Nat.cast_pow, sq]
      exact mul_le_mul_of_nonneg_right (h _ (hz _ hw)) (by positivity)
    _ = R * (S.card : ℝ) := by
      rw [← mul_sum, ← Nat.cast_sum]
      exact congrArg (fun n : ℕ => R*(n:ℝ)) (card_eq_sum_card_image f S).symm
    _ = _ := by rw [show S.card = D.card * D.card from card_product _ _,Nat.cast_mul,sq]

variable {p n d k : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {M ε : ℝ}

theorem difference_size (ha : Small A k) (hA : A.card = n) :
    ((embed A - embed A).card:ℝ) ≤ (k:ℝ)^2*n := by
  have h := (card_le_card (embed_diff A)).trans ((embed_card _).le.trans ha.difference_card)
  rw [hA] at h
  exact_mod_cast h

theorem difference_energy (pc : AreaBound d k ε M) (hM : 0 < M)
    (hn : 0 < n) (hp : n^2 ≤ p) (ha : Small A k) (hA : A.card = n) :
    ((diff (embed A)).mulEnergy (diff (embed A)) : ℝ) ≤
      ((k:ℝ)^4*M) * (n:ℝ)^ε * (n:ℝ)^2 := by
  have ht : (A-A).card ≤ budget k*n := by
    apply ha.difference_card.trans
    rw [hA]
    exact Nat.mul_le_mul_right _ (by unfold budget; omega)
  have hD : ((diff (embed A)).card:ℝ) ≤ (k:ℝ)^2*n :=
    (Nat.cast_le.mpr card_erase_le).trans (difference_size ha hA)
  apply (product_cost _ (by simp [diff]) (R := M*(n:ℝ)^ε) ?_).trans
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD 2)
      (by positivity)).trans_eq (by ring)
  intro t hne
  have hbox : 1 ≤ envelope d := by unfold envelope; omega
  have h := pc p n (A-A) (A-A) hn hp ha.difference ha.difference ht ht
    (productCurve 1 X t) (product_pathfree (by decide) (by simp) hne)
    (product_box hbox (by simpa using hbox) _)
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  obtain ⟨hu,hv⟩ := mem_product.mp hw
  exact mem_filter.mpr ⟨mem_product.mpr ⟨embed_diff _ (mem_erase.mp hu).2,
    embed_diff _ (mem_erase.mp hv).2⟩, by
      rw [value, productCurve, pow_one, evalEval_sub, evalEval_mul, evalEval_X,
        evalEval_C, evalEval_C, eval_X, eval_C, sub_eq_zero]
      exact he⟩

end BeyondBox.StructuredEnergy
