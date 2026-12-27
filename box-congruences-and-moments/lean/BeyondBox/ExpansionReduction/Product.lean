module

public import BeyondBox.ExpansionReduction.Components
public import BeyondBox.StructuredEnergy.Collision

/-!
# Nonconstant leading coefficients and the mixed product fibres
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open scoped Pointwise
open BeyondBox.StructuredEnergy

variable {K : Type*} [Field K] {e d : ℕ} {L : K[X]} {t : K}

/-- The fibre equation for the product of a power and a row coefficient. -/
def productCurve (e : ℕ) (L : K[X]) (t : K) : K[X][Y] :=
  X^e * C L - C (C t)

lemma product_box (he : e ≤ d) (hL : L.natDegree ≤ d) (t : K) :
    BoxDeg (productCurve e L t) d := by
  constructor
  · rw [productCurve]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by simp))
    rw [natDegree_X_pow, natDegree_C, add_zero]
    exact he
  · rw [productCurve, map_sub, map_mul, map_pow, Bivariate.swap_Y, Bivariate.swap_C,
      Bivariate.swap_C_C]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by simp))
    rw [natDegree_pow, natDegree_C, mul_zero, zero_add, natDegree_map]
    exact hL

lemma product_pathfree (he : 0 < e) (hL : 0 < L.natDegree) (ht : t ≠ 0) :
    PathFree (productCurve e L t) := by
  intro U V h
  rw [productCurve, map_sub, map_mul, map_pow, along_X, along_C, along_C, C_comp,
    sub_eq_zero] at h
  have hne : U^e * L.comp V ≠ 0 := h.trans_ne (C_ne_zero.mpr ht)
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hne
  have heq := congrArg Polynomial.natDegree h
  rw [natDegree_mul hu hv, natDegree_pow, natDegree_comp, natDegree_C] at heq
  obtain ⟨h1,h2⟩ := Nat.add_eq_zero_iff.mp heq
  exact ⟨(mul_eq_zero.mp h1).resolve_left he.ne', (mul_eq_zero.mp h2).resolve_left hL.ne'⟩

variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {R : ℝ}
variable {F : (ZMod p)[X][Y]}

private lemma good_member {E : Type*} [Field E] {G : E[X][Y]} {D : Finset E} {z : E}
    (hz : z ∈ good G D) : z ∈ D ∧ G.leadingCoeff.eval z ≠ 0 := mem_filter.mp hz

lemma product_fibre (h : BoxDeg F d) (he : 0 < F.natDegree)
    (hL : 0 < F.leadingCoeff.natDegree) (hR : 0 ≤ R)
    (pc : PlaneEstimate p d (A-A) B R) {t : ZMod p} (ht : t ≠ 0) :
    ((fibre (diff A ×ˢ good F B)
      (fun w => w.1^F.natDegree * F.leadingCoeff.eval w.2) t).card : ℝ) ≤
      (d:ℝ)*(R+2*d^3) := by
  let L := F.leadingCoeff.map (up p)
  have hd : L.natDegree = F.leadingCoeff.natDegree := natDegree_map _
  have hpc := pathfree_bound hR pc
    (product_pathfree he (hL.trans_eq hd.symm) ((_root_.map_ne_zero (up p)).mpr ht))
    (product_box h.1 (hd.trans_le ((coeff_degree F _).trans h.2)) _)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hpc
  intro w hw
  obtain ⟨hw, hw'⟩ := mem_fibre.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hw
  refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_erase.mp hx).2,(good_member hy).1⟩, ?_⟩
  rw [value, productCurve, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X,
    evalEval_C, evalEval_C, eval_C, sub_eq_zero]
  simpa only [L, eval_map_apply, map_mul, map_pow] using congrArg (up p) hw'

lemma product_energy (h : BoxDeg F d) (he : 0 < F.natDegree)
    (hL : 0 < F.leadingCoeff.natDegree) (hR : 0 ≤ R)
    (pc : PlaneEstimate p d (A-A) B R) :
    (aux F.natDegree (fun y => F.leadingCoeff.eval y) (diff A) (good F B) : ℝ) ≤
      ((A-A).card:ℝ)*B.card*((d:ℝ)*(R+2*d^3)) := by
  let S := diff A ×ˢ good F B
  let f := fun w : ZMod p × ZMod p => w.1^F.natDegree * F.leadingCoeff.eval w.2
  have ht : ∀ w ∈ S, f w ∈ S.image f := fun _ => mem_image_of_mem _
  have hS : S.card ≤ (A-A).card * B.card := by
    rw [show S = diff A ×ˢ good F B from rfl, card_product]
    exact Nat.mul_le_mul (card_le_card (erase_subset _ _)) (card_le_card fun _ hx => (good_member hx).1)
  have hh : (∑ t ∈ S.image f, ((fibre S f t).card:ℝ)) = S.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := f) (t := S.image f) ht).symm
  change ((collisions S f).card:ℝ) ≤ _
  rw [collisions_eq_sum ht, Nat.cast_sum]
  refine le_trans (b := (∑ t ∈ S.image f, ((fibre S f t).card:ℝ))*((d:ℝ)*(R+2*d^3))) ?_ ?_
  · rw [sum_mul]
    refine sum_le_sum ?_
    intro t hti
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hti
    obtain ⟨hx,hy⟩ := mem_product.mp hw
    have hn : f w ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (mem_erase.mp hx).1) (good_member hy).2
    rw [Nat.cast_pow, sq]
    exact mul_le_mul_of_nonneg_left (product_fibre h he hL hR pc hn) (by positivity)
  · rw [hh]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)

end BeyondBox.ExpansionReduction
