module

public import BeyondBox.ArithmeticChart.Cost
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Pseudo-division along a prescribed degree stratum
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {R S : Type*} [CommRing R] [CommRing S] {r k : ℕ} {h q : R[X]}

/-- Cancel coefficient r+k without division. The specialization rather
than the symbolic divisor is required to have degree r. -/
def cancelTop (h q : R[X]) (r k : ℕ) : R[X] :=
  C (h.coeff r) * q - C (q.coeff (r+k)) * (h * X^k)

def reduceBy (h q : R[X]) (r : ℕ) : ℕ → R[X]
  | 0 => q
  | k+1 => reduceBy h (cancelTop h q r k) r k

theorem map_reduce (u : R →+* S) (h q : R[X]) (r k : ℕ) :
    (reduceBy h q r k).map u = reduceBy (h.map u) (q.map u) r k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [reduceBy,ih,cancelTop,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_pow,map_X,map_C,coeff_map]

theorem cancelTop_degree (hr : 0 < r) (hh : h.natDegree = r)
    (hq : q.natDegree < r+(k+1)) : (cancelTop h q r k).natDegree < r+k := by
  suffices (cancelTop h q r k).natDegree ≤ r+k-1 by omega
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [cancelTop,coeff_sub,coeff_C_mul,coeff_C_mul]
  by_cases he : i = r+k
  · rw [he,coeff_mul_X_pow,mul_comm,sub_self]
  · rw [coeff_mul_X_pow',ite_eq_left (by omega),coeff_eq_zero_of_natDegree_lt
      (show q.natDegree < i by omega),coeff_eq_zero_of_natDegree_lt
      (show h.natDegree < i-k by omega),mul_zero,mul_zero,sub_self]

theorem reduce_degree (hr : 0 < r) (hh : h.natDegree = r)
    (hq : q.natDegree < r+k) : (reduceBy h q r k).natDegree < r := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => exact ih (cancelTop_degree hr hh hq)

theorem reduce_dvd (hh : h ∣ q) (r k : ℕ) : h ∣ reduceBy h q r k := by
  induction k generalizing q with
  | zero => exact hh
  | succ k ih =>
    rw [reduceBy]
    exact ih (dvd_sub (dvd_mul_of_dvd_right hh _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _))

theorem reduce_eval [IsDomain R] {z : R} (hz : h.eval z = 0) (hl : h.coeff r ≠ 0)
    (q : R[X]) (k : ℕ) :
    (reduceBy h q r k).eval z = 0 ↔ q.eval z = 0 := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [reduceBy,ih]
    simp [cancelTop,hz,hl]

variable {σ : Type*} {M a b : ℕ} {H Q : (Form σ)[X]}

/-- A bound on every symbolic coefficient, with no condition on the
degrees of the univariate polynomials before specialization. -/
def Short (M a : ℕ) (H : (Form σ)[X]) := ∀ i, Cost M a (H.coeff i)

theorem Short.mono (h : Short M a H) (hab : a ≤ b) : Short M b H :=
  fun i => (h i).mono hab

theorem Short.cancelTop (hH : Short M a H) (hQ : Short M b Q) (r k : ℕ) :
    Short M (a+b+1) (cancelTop H Q r k) := by
  intro i
  rw [ArithmeticChart.cancelTop,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow']
  apply (Cost.mul (hH _) (hQ _)).sub
  rw [mul_comm]
  apply Cost.mul _ (hQ _)
  split
  · exact hH _
  · exact Cost.zero

theorem Short.reduce (hH : Short M a H) (hQ : Short M b Q) (r k : ℕ) :
    Short M (b+(a+1)*k) (reduceBy H Q r k) := by
  induction k generalizing b Q with
  | zero => simpa [reduceBy] using hQ
  | succ k ih =>
    rw [reduceBy,show b+(a+1)*(k+1) = a+b+1+(a+1)*k by ring]
    exact ih (hH.cancelTop hQ r k)

end BeyondBox.ArithmeticChart
