module

public import BeyondBox.CommonFrequency.DigitTest
public import BeyondBox.CommonFrequency.Rows

/-!
# The initial rectangle convention agrees with the common-frequency count
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open BeyondBox.MultiplierMoment

theorem initial_sum {M : Type*} [AddCommMonoid M] (x : ℕ) (f : ℤ → M) :
    ∑ i ∈ initial x, f i = ∑ i ∈ segmentN x, f i := by
  refine sum_bij' (fun i _ => i.toNat) (fun i _ => ↑i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_initial.mp hi
    exact mem_Icc.mpr (by omega)
  · intro i hi
    have := mem_Icc.mp hi
    exact mem_initial.mpr (by omega)
  · intro i hi
    have := mem_initial.mp hi
    omega
  · intro i _
    simp
  · intro i hi
    have := mem_initial.mp hi
    rw [Int.toNat_of_nonneg (by omega)]

theorem count_initial {q : ℕ} [NeZero q] (a x y : ℕ) {R : ℕ} (hR : 0 < R) :
    (F q a (initial x) (initial y) (initial R) : ℝ) =
      R * window (row (Ioc 0 x) R a) y (0 : ZMod q) := by
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hx : Ioc 0 x = segmentN x := by ext i; simp [segmentN]; omega
  rw [F,← sum_boole,sum_product,window,mul_sum,hx]
  simp only [initial_sum,sum_product,row,zero_add,mul_div_cancel₀ _ hr,raw,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
  simp only [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast]

end BeyondBox.CommonFrequency
