module

public import BeyondBox.CubicHessian.Gradient
public import Mathlib.Algebra.DualNumber

/-!
# Dual-number certificates for the translated gradient
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open SquareAlgebra Icosahedron TrivSqZeroExt

variable {K : Type*} [Field K]

def jet (x dx : K) : DualNumber K := inl x + inr dx

@[simp] theorem fst_jet (x dx : K) : (jet x dx).fst = x := by simp [jet]
@[simp] theorem snd_jet (x dx : K) : (jet x dx).snd = dx := by simp [jet]

private theorem fst_num (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : DualNumber K).fst = OfNat.ofNat n := rfl
private theorem snd_num (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : DualNumber K).snd = 0 := rfl

def gradientA (d u v : DualNumber K) : DualNumber K × DualNumber K :=
  (-Rd d u v * (Rv d u v)⁻¹, -Ru d u v * (Rv d u v)⁻¹)

set_option maxHeartbeats 1700000 in
theorem R_jet (d u v x y z : K) :
    R (jet d x) (jet u y) (jet v z) =
    jet (R d u v) (Rd d u v * x + Ru d u v * y + Rv d u v * z) := by
  apply TrivSqZeroExt.ext
  · simp [R]
    rfl
  · simp [R, Rd, Ru, Rv, R₁, R₂, smul_eq_mul, nsmul_eq_mul]
    rw [fst_num 16, snd_num 16, fst_num 840, snd_num 840, fst_num 13624, snd_num 13624,
      fst_num 68280, snd_num 68280, fst_num 91032, snd_num 91032, fst_num 54720, snd_num 54720,
      fst_num 109600, snd_num 109600, fst_num 24000, snd_num 24000, fst_num 332, snd_num 332,
      fst_num 9240, snd_num 9240, fst_num 44284, snd_num 44284, fst_num 36240, snd_num 36240,
      fst_num 28400, snd_num 28400, fst_num 4, snd_num 4, fst_num 90, snd_num 90,
      fst_num 1386, snd_num 1386, fst_num 6480, snd_num 6480, fst_num 27, snd_num 27]
    ring

set_option maxHeartbeats 1700000 in
theorem Rd_jet (d u v x y z : K) :
    Rd (jet d x) (jet u y) (jet v z) =
    jet (Rd d u v) (Rdd d u v * x + Rdu d u v * y + Rdv d u v * z) := by
  apply TrivSqZeroExt.ext
  · simp [Rd]
    rfl
  · simp [Rd, Rdd, Rdu, Rdv, smul_eq_mul, nsmul_eq_mul]
    rw [fst_num 32, snd_num 32, fst_num 2520, snd_num 2520, fst_num 54496, snd_num 54496,
      fst_num 341400, snd_num 341400, fst_num 546192, snd_num 546192, fst_num 383040, snd_num 383040,
      fst_num 876800, snd_num 876800, fst_num 216000, snd_num 216000, fst_num 664, snd_num 664,
      fst_num 27720, snd_num 27720, fst_num 177136, snd_num 177136, fst_num 181200, snd_num 181200,
      fst_num 170400, snd_num 170400, fst_num 90, snd_num 90, fst_num 2772, snd_num 2772,
      fst_num 19440, snd_num 19440]
    ring

set_option maxHeartbeats 1700000 in
theorem Ru_jet (d u v x y z : K) :
    Ru (jet d x) (jet u y) (jet v z) =
    jet (Ru d u v) (Rdu d u v * x + Ruu d u v * y + Ruv d u v * z) := by
  apply TrivSqZeroExt.ext
  · simp [Ru]
    rfl
  · simp [Ru, Rdu, Ruu, Ruv, smul_eq_mul, nsmul_eq_mul]
    rw [fst_num 112, snd_num 112, fst_num 5040, snd_num 5040, fst_num 68120, snd_num 68120,
      fst_num 273120, snd_num 273120, fst_num 273096, snd_num 273096, fst_num 109440, snd_num 109440,
      fst_num 109600, snd_num 109600, fst_num 1328, snd_num 1328, fst_num 27720, snd_num 27720,
      fst_num 88568, snd_num 88568, fst_num 36240, snd_num 36240, fst_num 12, snd_num 12,
      fst_num 180, snd_num 180, fst_num 1386, snd_num 1386]
    ring

set_option maxHeartbeats 1700000 in
theorem Rv_jet (d u v x y z : K) :
    Rv (jet d x) (jet u y) (jet v z) =
    jet (Rv d u v) (Rdv d u v * x + Ruv d u v * y + Rvv d u v * z) := by
  apply TrivSqZeroExt.ext
  · simp [Rv, R₁, R₂]
    rfl
  · simp [Rv, Rdv, Ruv, Rvv, R₁, R₂, smul_eq_mul, nsmul_eq_mul]
    rw [fst_num 332, snd_num 332, fst_num 9240, snd_num 9240, fst_num 44284, snd_num 44284,
      fst_num 36240, snd_num 36240, fst_num 28400, snd_num 28400, fst_num 4, snd_num 4,
      fst_num 90, snd_num 90, fst_num 1386, snd_num 1386, fst_num 6480, snd_num 6480,
      fst_num 2, snd_num 2, fst_num 81, snd_num 81]
    ring

private theorem grad_jet (a b h s : K) :
    -jet a b * (jet h s)⁻¹ = jet (-a / h) ((-b - (-a / h) * s) / h) := by
  apply TrivSqZeroExt.ext
  · simp [div_eq_mul_inv]
  · simp [smul_eq_mul, div_eq_mul_inv]
    ring

theorem tangent_sheet (d u v x y : K) (h : R d u v = 0) (hr : Rv d u v ≠ 0) :
    let w := jet v ((gradient d u v).1*x + (gradient d u v).2*y)
    let H := hessian d u v
    R (jet d x) (jet u y) w = 0 ∧ gradientA (jet d x) (jet u y) w =
      (jet (gradient d u v).1 (H.1*x+H.2.1*y), jet (gradient d u v).2 (H.2.1*x+H.2.2*y)) := by
  dsimp only
  constructor
  · rw [R_jet, h]
    have h₁ : Rv d u v * (gradient d u v).1 = -Rd d u v := mul_div_cancel₀ _ hr
    have h₂ : Rv d u v * (gradient d u v).2 = -Ru d u v := mul_div_cancel₀ _ hr
    rw [mul_add, ← mul_assoc (Rv d u v), h₁, ← mul_assoc (Rv d u v), h₂]
    have e (a b : K) : a*x + b*y + (-a*x + -b*y) = 0 := by ring
    rw [e]
    simp [jet]
  · rw [gradientA, Rd_jet, Ru_jet, Rv_jet, grad_jet, grad_jet]
    apply Prod.ext <;> simp only [hessian, entry, gradient] <;> congr 1 <;> ring

end BeyondBox.CubicHessian
