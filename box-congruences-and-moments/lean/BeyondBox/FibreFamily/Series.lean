module

public import BeyondBox.FibreFamily.Gauss
public import Mathlib.RingTheory.LaurentSeries

/-!
# Coefficientwise differentiation in a complete discrete valuation field
-/

@[expose] public section

noncomputable section

open HahnSeries BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {L K : Type} [Field L] [Field K] {D : Scale K} {A : Subfield K}

private theorem sub_support (B : Derivation ℤ L L) (x : LaurentSeries L) :
    (x.map B).support ⊆ x.support :=
  Function.support_comp_subset (map_zero B) _

private theorem leibniz_series (B : Derivation ℤ L L) (x y : LaurentSeries L) :
    (x * y).map B = x * y.map B + y * x.map B := by
  rw [mul_comm y (x.map B)]
  ext i
  rw [map_coeff,coeff_mul,map_sum,coeff_add,
    coeff_mul_right' y.isPWO_support (sub_support B y),
    coeff_mul_left' x.isPWO_support (sub_support B x),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_coeff,map_coeff,mul_comm (B _)]

/-- A choice of coefficient field and uniformizer, with their order
and reduction conventions made explicit. -/
structure Expansion (D : Scale K) (A : Subfield K) where
  series : A ≃+* LaurentSeries (ground D A)
  step : ℝ
  positive : 0 < step
  high : ∀ x : A, ∀ t : ℝ, D.high x t ↔
    ∀ i : ℤ, i * step < t → (series x).coeff i = 0
  constant : ∀ (x : A) (h : D.high x 0),
    (series x).coeff 0 = residue D A x x.property h

namespace Expansion

variable (E : Expansion D A) (B : Derivation ℤ (ground D A) (ground D A))

def op : A →+ A where
  toFun x := E.series.symm ((E.series x).map B)
  map_zero' := by
    rw [map_zero]
    have he : (0 : LaurentSeries (ground D A)).map B = 0 := by ext; simp
    rw [he,map_zero]
  map_add' x y := by
    rw [map_add E.series,← map_add E.series.symm]
    congr 1
    ext
    simp only [map_coeff,coeff_add,map_add]

theorem apply_op (x : A) : E.series (E.op B x) = (E.series x).map B :=
  E.series.apply_symm_apply _

def lift : Derivation ℤ A A where
  toLinearMap := (E.op B).toIntLinearMap
  map_one_eq_zero' := by
    change E.op B 1 = 0
    apply E.series.injective
    rw [apply_op,map_one,map_zero]
    ext i
    rw [map_coeff,coeff_one,coeff_zero]
    split <;> simp
  leibniz' x y := by
    change E.op B (x*y) = x • E.op B y + y • E.op B x
    rw [smul_eq_mul,smul_eq_mul]
    apply E.series.injective
    rw [apply_op,map_mul,map_add,map_mul,map_mul,apply_op,apply_op,leibniz_series]

theorem coeff (x : A) (i : ℤ) :
    (E.series (E.lift B x)).coeff i = B ((E.series x).coeff i) := by
  change (E.series (E.op B x)).coeff i = _
  rw [apply_op,map_coeff]

theorem preserve (x : A) (t : ℝ) (h : D.high x t) : D.high (E.lift B x) t := by
  rw [E.high]
  intro i hi
  rw [E.coeff,(E.high _ _).mp h i hi,map_zero]

theorem reduce (x : A) (h : D.high x 0) :
    residue D A (E.lift B x) (E.lift B x).property (E.preserve B x 0 h) =
      B (residue D A x x.property h) := by
  rw [← E.constant,← E.constant,E.coeff]

end Expansion

end BeyondBox.FibreFamily
