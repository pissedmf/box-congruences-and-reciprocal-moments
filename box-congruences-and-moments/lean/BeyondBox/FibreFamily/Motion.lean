module

public import BeyondBox.FibreFamily.Gauss
public import BeyondBox.Size.Equation

/-!
# Weighted substitutions in the moving coefficient table
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z r : K} {m : ℕ} {γ : ℝ}

/-- The common denominator is absorbed in the root, so that its order
times the denominator is the reciprocal contact length. -/
structure Root (D : Scale K) (A : Subfield K) (r : K) (m : ℕ) where
  den : ℕ
  step : ℝ
  nonneg : 0 ≤ step
  value : D.Exact r step
  ground : r ∈ A
  slope : den * step = 1 / (m : ℝ)
  positive : 0 < m

structure Motion (R : Root D A r m) (γ : ℝ) where
  cap : ℕ
  weight : cap * R.step = γ
  table : K[X]
  bounded : table.natDegree ≤ 2*m
  integral : Integral D A table

namespace Motion

variable {R : Root D A r m} (M : Motion R γ)

def factor (i : ℕ) := r ^ (i*R.den - M.cap)

def move := ∑ i ∈ M.table.support, C (M.factor i * M.table.coeff i) * X^i

theorem coeff (i : ℕ) : M.move.coeff i = M.factor i * M.table.coeff i := by
  rw [move,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj)]
  intro hi
  rw [coeff_C_mul_X_pow,ite_eq_left rfl,notMem_support_iff.mp hi,mul_zero]

theorem bounded_move : M.move.natDegree ≤ 2*m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff,coeff_eq_zero_of_natDegree_lt (M.bounded.trans_lt hi),mul_zero]

theorem integral_move : Integral D A M.move := by
  constructor
  · intro i
    rw [coeff]
    exact A.mul_mem (A.pow_mem R.ground _) (M.integral.mem i)
  intro i
  rw [coeff]
  exact D.lower (D.mul (R.value.pow (i*R.den-M.cap)).high (M.integral.high i))
    (by have := R.nonneg; positivity)

theorem bound : Ramp D (1/(m:ℝ)) γ M.move := by
  intro i
  rw [coeff]
  apply D.lower (D.mul (R.value.pow (i*R.den-M.cap)).high (M.integral.high i))
  have he : (i:ℝ) * R.den - M.cap ≤ ((i*R.den - M.cap:ℕ):ℝ) := by
    rw [← Nat.cast_mul,sub_le_iff_le_add,← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  have hh := mul_le_mul_of_nonneg_right he R.nonneg
  rw [sub_mul,mul_assoc,M.weight,R.slope] at hh
  rwa [add_zero]

theorem low {i : ℕ} (hi : i*R.den ≤ M.cap) :
    M.integral_move.reduce.coeff i = M.integral.reduce.coeff i := by
  rw [Integral.coeff,Integral.coeff]
  apply Subtype.ext
  apply congrArg D.red
  apply Subtype.ext
  change M.move.coeff i = M.table.coeff i
  rw [coeff,factor,Nat.sub_eq_zero_of_le hi,pow_zero,one_mul]

theorem frozen {l : ℕ} (h : X^l ∣ M.table) : X^l ∣ M.move := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff,X_pow_dvd_iff.mp h i hi,mul_zero]

end Motion

end BeyondBox.FibreFamily
