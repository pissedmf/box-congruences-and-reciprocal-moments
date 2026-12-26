module

public import BeyondBox.Jacobian.Columns
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Coefficient derivations and differentiation in the path parameter
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix
open scoped Classical

namespace BeyondBox.Jacobian

variable {ι F : Type*} [Fintype ι] [Field F] (D : Derivation ℤ F F)

def vary : Derivation ℤ F[X] F[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

theorem coeff_vary (f : F[X]) (n : ℕ) : (vary D f).coeff n = D (f.coeff n) := rfl

theorem vary_at_zero (f : F[X]) : (vary D f).eval 0 = D (f.eval 0) := by
  rw [← coeff_zero_eq_eval_zero,coeff_vary,coeff_zero_eq_eval_zero]

theorem vary_constant (x : F) : vary D (C x) = C (D x) := by
  ext i
  rw [coeff_vary,coeff_C,coeff_C]
  split <;> simp

theorem degree_vary (f : F[X]) : (vary D f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_vary,coeff_eq_zero_of_natDegree_lt hn,map_zero]

theorem vary_comp {P : F[X]} (hP : ∀ n, D (P.coeff n) = 0) (f : F[X]) :
    vary D (P.comp f) = P.derivative.comp f * vary D f := by
  have he : D.mapCoeffs P = 0 := by
    ext i
    exact hP i
  have h := D.apply_aeval_eq' (vary D) (Algebra.linearMap F F[X])
    (fun x => (vary_constant D x).symm) f P
  rw [he,map_zero,map_zero,zero_add,smul_eq_mul] at h
  rwa [comp_eq_aeval,comp_eq_aeval]

variable {P : F[X]} {f : ι → F[X]} {z : F}

theorem constraint (hP : ∀ n, D (P.coeff n) = 0) (h : ∑ i, P.comp (f i) = C z) :
    (∑ i, P.derivative.comp (f i) * vary D (f i)).natDegree = 0 := by
  have he := congrArg (vary D) h
  simp only [map_sum,vary_comp D hP,vary_constant] at he
  rw [he,natDegree_C]

theorem tangent (h : ∑ i, P.comp (f i) = C z) :
    ∑ i, P.derivative.comp (f i) * (f i).derivative = 0 := by
  have he := congrArg derivative h
  simp only [derivative_sum,derivative_comp,derivative_C] at he
  simpa only [mul_comm] using he

theorem leading {p : F[X]} (hp : (p.natDegree : F) ≠ 0) :
    p.derivative ≠ 0 ∧ p.derivative.natDegree = p.natDegree - 1 := by
  have hn : p.natDegree ≠ 0 := fun he => hp (by rw [he,Nat.cast_zero])
  have hz : p ≠ 0 := fun he => hn (by rw [he,natDegree_zero])
  have h : p.derivative.coeff (p.natDegree-1) ≠ 0 := by
    rw [coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
      ← Nat.cast_one (R := F), ← Nat.cast_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hz) hp
  exact ⟨fun he => h (by rw [he,coeff_zero]),
    le_antisymm (natDegree_derivative_le _) (le_natDegree_of_ne_zero h)⟩

end BeyondBox.Jacobian
