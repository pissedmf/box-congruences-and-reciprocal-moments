module

public import BeyondBox.Geometry.Determinant

/-!
# A test form for the archimedean norm of the primitive wedge

Evaluate the digit rows against an orthonormal basis of their scaled
subspace. In the auxiliary rows take an integral minor of full rank.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory Matrix
open scoped Classical

namespace BeyondBox.Joint

variable {I J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] {h : Widths D} {U : Submodule ℝ (Space D)}
  [IsZLattice ℝ (h.lattice U)]

def rows (e : OrthonormalBasis I ℝ U) (i : I) := innerₗ (Space D) (e i : Space D)

omit [DecidableEq I] in
theorem bounded (e : OrthonormalBasis I ℝ U) (i : I) (x : Space D) :
    |rows e i x| ≤ ‖x‖ := by
  have hn : ‖(e i : Space D)‖ = 1 := e.norm_eq_one i
  exact (abs_real_inner_le_norm (e i : Space D) x).trans (by rw [hn,one_mul])

def evaluated (B : Basis I ℤ (h.lattice U)) (f : I → Space D →ₗ[ℝ] ℝ) :=
  Matrix.of fun i j => f i (h.scale (h.digits U (B j)))

theorem arch (B : Basis I ℤ (h.lattice U)) (e : OrthonormalBasis I ℝ U) :
    |(evaluated B (rows e)).det| = ZLattice.covolume (h.lattice U) volume := by
  have he : evaluated B (rows e) = e.toBasis.toMatrix (Subtype.val ∘ B) := by
    ext i j
    rw [Basis.toMatrix_apply,e.coe_toBasis_repr_apply,e.repr_apply_apply]
    simp only [evaluated,of_apply,Widths.scale_digits,Function.comp_apply]
    exact (Submodule.coe_inner U _ _).symm
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume B e.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
    e.coe_toBasis,Measure.real,e.volume_parallelepiped,ENNReal.toReal_one,mul_one,
    Basis.det_apply,he]

theorem integral (A : Matrix J J ℤ) (ha : A.det ≠ 0) :
    (1:ℝ) ≤ |((Int.castRingHom ℝ).mapMatrix A).det| := by
  rw [← RingHom.map_det,Int.coe_castRingHom]
  exact_mod_cast Int.one_le_abs ha

/-- The top right block is arbitrary, allowing any lifts of an auxiliary
basis. The bottom left block is zero by definition of the digit kernel. -/
theorem lower (B : Basis I ℤ (h.lattice U)) (e : OrthonormalBasis I ℝ U)
    (A : Matrix J J ℤ) (ha : A.det ≠ 0) (C : Matrix I J ℝ) :
    ZLattice.covolume (h.lattice U) volume ≤
      |(fromBlocks (evaluated B (rows e)) C 0 ((Int.castRingHom ℝ).mapMatrix A)).det| := by
  rw [det_fromBlocks_zero₂₁,abs_mul,arch]
  exact le_mul_of_one_le_right (ZLattice.covolume_pos _ _).le (integral A ha)

end BeyondBox.Joint
