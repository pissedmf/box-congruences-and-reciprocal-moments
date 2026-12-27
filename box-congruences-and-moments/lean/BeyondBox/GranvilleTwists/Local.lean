module

public import BeyondBox.GranvilleTwists.Discriminant
public import Mathlib.Algebra.QuadraticAlgebra.Rat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Good-prime local equations and the parity of unramified contacts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

abbrev Quad (d : ℤ) := QuadraticAlgebra ℚ (d:ℚ) 0

/-- Squaring an irrational element of the quadratic algebra can give
a rational result only when the element has zero real part. -/
theorem rational_square {d : ℤ} {z : Quad d} {q : ℚ} (hz : z.im ≠ 0)
    (he : z^2 = algebraMap ℚ (Quad d) q) : (d:ℚ)*z.im^2 = q := by
  have hi := congrArg QuadraticAlgebra.im he
  have hr := congrArg QuadraticAlgebra.re he
  simp only [sq,QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_im,zero_mul,add_zero] at hi
  have h : z.re = 0 := by
    apply mul_right_cancel₀ hz
    linarith only [hi]
  simp only [sq,QuadraticAlgebra.re_mul,QuadraticAlgebra.algebraMap_re,h,zero_mul,
    zero_add,mul_assoc] at hr
  simpa only [sq] using hr

/-- Specialization in a local trivialization at a good odd prime.
Here `b` is the value of a branch equation and `u` is a local unit. -/
def LocalEquation (d : ℤ) (p r : ℕ) : Prop :=
  p.Prime ∧ ∃ b u : ℚ, b ≠ 0 ∧ u ≠ 0 ∧ padicValRat p b = r ∧ padicValRat p u = 0 ∧
    ∃ z : Quad d, z.im ≠ 0 ∧ z^2 = algebraMap ℚ (Quad d) (b*u)

theorem LocalEquation.parity {d : ℤ} {p r : ℕ} (h : LocalEquation d p r)
    (hd : d ≠ 0) (hp : p ∉ (discrim d).primeFactors) : Even r := by
  obtain ⟨hprime,b,u,hb,hu,hr,hunit,z,hz,he⟩ := h
  have hnd : ¬ (p:ℤ) ∣ d := by
    intro hdiv
    have ha : p ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv)
    apply hp
    refine Nat.mem_primeFactors.mpr ⟨hprime,ha.trans ?_,(discrim_pos hd).ne'⟩
    unfold discrim
    split
    · exact dvd_rfl
    exact dvd_mul_left _ _
  let _ : Fact p.Prime := ⟨hprime⟩
  have h := congrArg (padicValRat p) (rational_square hz he)
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  rw [padicValRat.mul hd' (pow_ne_zero _ hz),padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd hnd,padicValRat.pow,padicValRat.mul hb hu,hr,hunit] at h
  exact ⟨(padicValRat p z.im).toNat,by omega⟩

end BeyondBox.GranvilleTwists
