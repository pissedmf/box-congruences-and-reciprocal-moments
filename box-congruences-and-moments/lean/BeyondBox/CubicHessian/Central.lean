module

public import BeyondBox.CubicHessian.Roots

/-!
# A nonzero Hessian determinant over the central fibre
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open Icosahedron SquareAlgebra CubicFourier

variable {K : Type*} [Field K]

theorem central_gradient {x : K} (hx : R 1 0 x = 0) (hv : Rv 1 0 x ≠ 0) :
    (gradient 1 0 x).1 = 3*x ∧ tangent x (gradient 1 0 x).2 := by
  constructor
  · change -Rd 1 0 x / Rv 1 0 x = _
    apply (div_eq_iff hv).mpr
    simp only [Rd,Rv,R₁,R₂,R] at *
    linear_combination -9*hx
  · have he : (gradient 1 0 x).2 * Rv 1 0 x = -Ru 1 0 x := div_mul_cancel₀ _ hv
    unfold tangent
    simp only [Ru,Rv,R₁,R₂] at he
    linear_combination he

theorem central_hessian {x : K} (hx : R 1 0 x = 0) (hv : Rv 1 0 x ≠ 0) :
    (hessian 1 0 x).1 = 6*x ∧ (hessian 1 0 x).2.1 = 2*(gradient 1 0 x).2 := by
  have he : (gradient 1 0 x).2 * Rv 1 0 x = -Ru 1 0 x := div_mul_cancel₀ _ hv
  simp only [hessian, entry, (central_gradient hx hv).1]
  constructor
  · apply (div_eq_iff hv).mpr
    simp only [Rdd,Rdv,Rvv,Rv,R₁,R₂,R] at *
    linear_combination -72*hx
  · apply (div_eq_iff hv).mpr
    simp only [Rdu,Rdv,Ruv,Rvv,Rv,R₁,R₂,Ru] at he ⊢
    linear_combination -8*he

private theorem pair_det {x y : K} (hx : R 1 0 x = 0) (hy : R 1 0 y = 0)
    (hv : Rv 1 0 x ≠ 0) (hw : Rv 1 0 y ≠ 0) :
    det (hessian 1 0 x - hessian 1 0 y) =
      detLead (x-y) ((gradient 1 0 x).2 - (gradient 1 0 y).2)
        ((hessian 1 0 x).2.2 - (hessian 1 0 y).2.2) := by
  obtain ⟨hx₁,hx₂⟩ := central_hessian hx hv
  obtain ⟨hy₁,hy₂⟩ := central_hessian hy hw
  simp only [det, detLead, Prod.fst_sub, Prod.snd_sub, hx₁,hx₂,hy₁,hy₂]
  ring

theorem central_pair [IsAlgClosed K] (hchar : (64980000 : K) ≠ 0) :
    ∃ x y : K, R 1 0 x = 0 ∧ R 1 0 y = 0 ∧ det (hessian 1 0 x - hessian 1 0 y) ≠ 0 := by
  obtain ⟨z,hz,h⟩ := central_roots hchar
  have hs i := central_simple hchar (h i)
  have hf i : F 0 (z i) = 0 := by rw [← R_one]; exact h i
  have ht i := (central_gradient (h i) (hs i)).2
  have hd := hessian_test (central_units hchar).1 hchar (z 0) (z 1) (z 2) _ _ _
    (hessian 1 0 (z 0)).2.2 (hessian 1 0 (z 1)).2.2 (hessian 1 0 (z 2)).2.2
    (hz.ne (by decide)) (hz.ne (by decide)) (hz.ne (by decide))
    (hf 0) (hf 1) (hf 2) (ht 0) (ht 1) (ht 2)
  rcases hd with ha | ha | ha
  · exact ⟨z 0,z 1,h 0,h 1, by rw [pair_det (h 0) (h 1) (hs 0) (hs 1)]; exact ha⟩
  · exact ⟨z 1,z 2,h 1,h 2, by rw [pair_det (h 1) (h 2) (hs 1) (hs 2)]; exact ha⟩
  · exact ⟨z 0,z 2,h 0,h 2, by rw [pair_det (h 0) (h 2) (hs 0) (hs 2)]; exact ha⟩

end BeyondBox.CubicHessian
