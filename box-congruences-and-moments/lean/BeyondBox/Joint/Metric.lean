module

public import BeyondBox.Joint.Projection

/-!
# Contracting the digit metric at infinity
-/

@[expose] public section

noncomputable section

open Module MeasureTheory Matrix
open scoped Classical

namespace BeyondBox.Joint

variable {I J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] {h : Widths D} {U : Submodule ℝ (Space D)}
  [IsZLattice ℝ (h.lattice U)]

def shrink (g h : Widths D) : Space D →ₗ[ℝ] Space D where
  toFun x := WithLp.toLp 2 fun i => (x i) * g.side i / h.side i
  map_add' x y := by ext i; simp [add_mul,add_div]
  map_smul' r x := by ext i; simp [mul_assoc,mul_div_assoc]

theorem contract {g : Widths D} (hg : ∀ i, g.side i ≤ h.side i) (x : Space D) :
    ‖shrink g h x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖x i * (g.side i:ℝ) / h.side i‖ ≤ ‖x i‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (h.positive i),
    abs_of_pos (g.positive i),div_le_iff₀ (h.positive i)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hg i)) (abs_nonneg _)

omit [Fintype D] in
theorem shrink_scale (g h : Widths D) (x : D → ℤ) : shrink g h (g.scale x) = h.scale x := by
  ext i
  change (((x i:ℝ)/g.side i) * g.side i) / h.side i = _
  rw [div_mul_cancel₀ _ (g.positive i).ne']
  rfl

variable {W : Type*} [Fintype W]

/-- The lower bound on the norm against unit rows is a definition of the
archimedean metric. A change to a projective maximum metric costs a
constant in bounded dimension. -/
structure AtInfinity (h : Widths D) (U : Submodule ℝ (Space D)) (W : Type*) where
  d : ℕ
  a : ℕ
  B : Basis (Fin d) ℤ (h.lattice U)
  A : Matrix W (Fin a) ℤ
  independent : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col
  g : Widths D
  width : ∀ i, g.side i ≤ h.side i
  size : ℝ
  test : ∀ (f : Fin d → Space D →ₗ[ℝ] ℝ), (∀ i x, |f i x| ≤ ‖x‖) →
    ∀ w : Fin a ↪ W, ∃ C : Matrix (Fin d) (Fin a) ℝ,
      |(fromBlocks (Matrix.of fun i j => f i (g.scale (h.digits U (B j))))
        C 0 ((Int.castRingHom ℝ).mapMatrix (A.submatrix w id))).det| ≤ size

theorem AtInfinity.bound (E : AtInfinity h U W) :
    ZLattice.covolume (h.lattice U) volume ≤ E.size := by
  obtain ⟨w,hw⟩ := aux_minor E.A E.independent
  obtain ⟨e⟩ := basis E.B
  let f (i) := (rows e i).comp (shrink E.g h)
  obtain ⟨C,hc⟩ := E.test f (fun i x => (bounded e i _).trans (contract E.width x)) w
  apply (lower E.B e _ hw C).trans
  simpa only [f,LinearMap.comp_apply,shrink_scale,evaluated] using hc

end BeyondBox.Joint
