module

public import BeyondBox.CubicHessian.Gradient
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Finite-order deformations of four independent branches
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open Icosahedron SquareAlgebra Polynomial

variable {K : Type*} [Field K]

theorem mod_X {f : K[X]} : X ∣ f ↔ f.eval 0 = 0 := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]

theorem approx_root (d u : K[X]) (x : K)
    (hf : R (d.eval 0) (u.eval 0) x = 0) (hg : Rv (d.eval 0) (u.eval 0) x ≠ 0)
    (n : ℕ) :
    ∃ y : K[X], y.eval 0 = x ∧ X ^ (n+1) ∣ R d u y := by
  induction n with
  | zero =>
    refine ⟨C x, eval_C, ?_⟩
    rw [pow_one, mod_X]
    simpa [R] using hf
  | succ n ih =>
    obtain ⟨y,hy,z,hz⟩ := ih
    let a := -z.eval 0 / Rv (d.eval 0) (u.eval 0) x
    let t : K[X] := X ^ (n+1)
    have ht : t.eval 0 = 0 := by simp [t]
    refine ⟨y + t*C a, by simp [ht,hy], ?_⟩
    let w := R₂ d u - 81*y - 27*(t*C a)
    have h : X ∣ z + C a * Rv d u y + t*(C a)^2*w := by
      rw [mod_X]
      have hv : (Rv d u y).eval 0 = Rv (d.eval 0) (u.eval 0) x := by
        simp [Rv,R₁,R₂,hy]
      rw [eval_add,eval_add,eval_mul,eval_C,hv,eval_mul,eval_mul,ht,zero_mul,zero_mul,add_zero]
      unfold a
      rw [div_mul_cancel₀ _ hg, add_neg_cancel]
    rw [R_translate, hz, pow_succ X (n+1)]
    change t*X ∣ t*z + t*C a * Rv d u y + (t*C a)^2*w
    rw [show t*z + t*C a * Rv d u y + (t*C a)^2*w =
      t * (z + C a * Rv d u y + t*(C a)^2*w) by ring]
    exact mul_dvd_mul_left _ h

end BeyondBox.CubicHessian
