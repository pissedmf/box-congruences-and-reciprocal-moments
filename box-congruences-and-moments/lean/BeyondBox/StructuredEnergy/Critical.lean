module

public import BeyondBox.StructuredEnergy.Pairs
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# The exceptional differences of critical values
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K] {Q : K[X]} {d : ℕ} {t : K}

def crit (Q : K[X]) : Finset K := Q.derivative.roots.toFinset.image fun x => Q.eval x

theorem crit_differences (hd : Q.natDegree ≤ d) :
    (crit Q - crit Q).card ≤ d^2 := by
  have h : (crit Q).card ≤ d := by
    apply card_image_le.trans
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hd)))
  rw [sq]
  exact card_sub_le.trans (Nat.mul_le_mul h h)

omit [DecidableEq K] in
theorem derivative_nonzero (hc : (Q.natDegree : K) ≠ 0) : Q.derivative ≠ 0 := by
  have hn : Q.natDegree ≠ 0 := by intro h; rw [h,Nat.cast_zero] at hc; contradiction
  have hQ : Q ≠ 0 := fun h => hn (by rw [h,natDegree_zero])
  have he := coeff_derivative Q (Q.natDegree-1)
  rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),coeff_natDegree] at he
  intro h
  rw [h,coeff_zero] at he
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hQ) hc he.symm

theorem no_critical_pair (hc : (Q.natDegree : K) ≠ 0) (ht : t ∉ crit Q - crit Q)
    (u v : K) (he : Q.eval u - Q.eval v = t) :
    Q.derivative.eval u ≠ 0 ∨ Q.derivative.eval v ≠ 0 := by
  by_contra! h
  have hm : ∀ x, Q.derivative.eval x = 0 → Q.eval x ∈ crit Q := fun x hx =>
    mem_image_of_mem _ (Multiset.mem_toFinset.mpr ((mem_roots (derivative_nonzero hc)).mpr hx))
  exact ht (he ▸ sub_mem_sub (hm _ h.1) (hm _ h.2))

end BeyondBox.StructuredEnergy
