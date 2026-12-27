module

public import BeyondBox.SquareSieve.Labels
public import BeyondBox.Icosahedron.Denominators

/-!
# Splitting of the scaled quintic in the full ring of integers
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra
open scoped NumberField

theorem monic_scaled {K : Type*} [CommRing K] [Nontrivial K] (d u v : K) :
    (scaledPoly d u v).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one 5 (scaledPoly_deg d u v).le ?_
  unfold scaledPoly scaled
  compute_degree!

theorem eval_scaled {K : Type*} [CommRing K] (d u v y : K) :
    (scaledPoly d u v).eval y = scaled d u v y := by simp [scaledPoly,scaled]

theorem map_scaled {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (d u v : K) :
    (scaledPoly d u v).map φ = scaledPoly (φ d) (φ u) (φ v) := by simp [scaledPoly,scaled]

theorem scaled_comp {K : Type*} [CommRing K] (d u v : K) :
    (scaledPoly d (d * u) (d ^ 3 * v)).comp (C d * X) =
      C (d ^ 5) * fPoly u v := by
  simp [scaledPoly,scaled,fPoly,f,add_comp,mul_comp,pow_comp,sub_comp,neg_comp]
  ring

theorem split_unscale {K : Type*} [Field K] {d u v : K}
    (h : (scaledPoly d u v).Splits) (hd : d ≠ 0) :
    (fPoly (u / d) (v / d ^ 3)).Splits := by
  have he := scaled_comp d (u/d) (v/d^3)
  rw [mul_div_cancel₀ _ hd,mul_div_cancel₀ _ (pow_ne_zero _ hd)] at he
  have hs := h.comp_of_natDegree_le_one (g := C d * X)
    (by rw [natDegree_C_mul hd,natDegree_X])
  rw [he] at hs
  exact hs.of_dvd (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hd))
    (fPoly_monic _ _).ne_zero) (dvd_mul_left _ _)

namespace Labels

variable {x : Triple} (L : Labels x)

abbrev field := fixedOf L.rep.ker

def inField (i : Fin 5) : L.field :=
  ⟨L.root i,(IntermediateField.mem_fixedField_iff _ _).mpr fun g hg => (L.ker g).mp hg i⟩

theorem inField_root (i : Fin 5) : (poly L.field x).eval (L.inField i) = 0 := by
  apply L.field.val.injective
  rw [map_zero]
  change L.field.val.toRingHom _ = _
  rw [← eval_map_apply,poly_map]
  exact (mem_roots (show poly ClosureQ x ≠ 0 from (fPoly_monic _ _).ne_zero)).mp
    ((L.roots _).mpr ⟨i,rfl⟩)

def integralRoot (hd : 0 < x.1) (i : Fin 5) : 𝓞 L.field := by
  refine ⟨(x.1 : L.field) * L.inField i,
    scaledPoly x.1 x.2.1 x.2.2, monic_scaled _ _ _, ?_⟩
  have he := L.inField_root i
  rw [poly,eval_fPoly,axisU,axisV] at he
  have hd' : (x.1 : L.field) ≠ 0 := by exact_mod_cast hd.ne'
  rw [eval₂_eq_eval_map, map_scaled]
  change (scaledPoly (x.1 : L.field) x.2.1 x.2.2).eval ((x.1 : L.field) * L.inField i) = 0
  rw [eval_scaled,scaled_eq _ _ _ _ hd',mul_div_cancel_left₀ _ hd',he,mul_zero]

theorem split_integral (hd : 0 < x.1) :
    (scaledPoly (x.1 : 𝓞 L.field) x.2.1 x.2.2).Splits := by
  let p := scaledPoly (x.1 : 𝓞 L.field) x.2.1 x.2.2
  have hs : univ.image (L.integralRoot hd) ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots (show p ≠ 0 from (monic_scaled _ _ _).ne_zero),IsRoot]
    apply (show Function.Injective (algebraMap (𝓞 L.field) L.field) from fun _ _ h =>
      NumberField.RingOfIntegers.ext h)
    rw [map_zero,← eval_map_apply]
    unfold p
    rw [map_scaled,map_intCast,map_intCast,map_intCast]
    have he := L.inField_root i
    rw [poly,eval_fPoly,axisU,axisV] at he
    have hd' : (x.1 : L.field) ≠ 0 := by exact_mod_cast hd.ne'
    change (scaledPoly _ _ _).eval ((x.1 : L.field) * L.inField i) = 0
    rw [eval_scaled,scaled_eq _ _ _ _ hd',mul_div_cancel_left₀ _ hd',he,mul_zero]
  have hi : Function.Injective (L.integralRoot hd) := by
    intro i j h
    have he : (x.1 : L.field) * L.inField i = (x.1 : L.field) * L.inField j :=
      congrArg (algebraMap (𝓞 L.field) L.field) h
    have hd' : (x.1 : L.field) ≠ 0 := by exact_mod_cast hd.ne'
    exact L.injective (congrArg Subtype.val (mul_left_cancel₀ hd' he))
  have hc := (card_le_card hs).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hc
  rw [splits_iff_card_roots]
  exact le_antisymm (card_roots' _) ((scaledPoly_deg _ _ _).le.trans hc)

end Labels

end BeyondBox.SquareSieve
