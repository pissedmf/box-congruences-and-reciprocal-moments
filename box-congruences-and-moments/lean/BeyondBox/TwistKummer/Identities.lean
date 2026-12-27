module

public import BeyondBox.TwistKummer.Branch
public import BeyondBox.TwistKummer.Heights
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial identities on the normalized double cover
-/

@[expose] public section

noncomputable section

open Polynomial Filter
open scoped Classical

namespace BeyondBox.TwistKummer


variable {A B : ℤ} {g : ℕ} {I : Type*}

def RationalMap.numerator (x : RationalMap) (A B : ℤ) : ℚ[X] :=
  x.num^3 + C (A:ℚ)*x.num*x.den^2 + C (B:ℚ)*x.den^3

theorem RationalMap.numerator_at (r : RationalMap) {t u : ℚ} (h : r.At t u) (A B : ℤ) :
    (r.numerator A B).eval t = cubic A B u * r.den.eval t ^ 3 := by
  simp only [numerator, eval_pow, eval_add, eval_mul, eval_C, h.2, cubic]
  ring

namespace Presentation

variable (Q : Presentation g I) {U : Set (ChartValue (cubic A B) I)}

/-- Identities in the polynomial ring, after clearing denominators. -/
structure Identities (Q : Presentation g I) (A B : ℤ) : Prop where
  square : (Q.x none).numerator A B * Q.scale.den ^ 2 =
    Q.binary.branch * Q.scale.num ^ 2 * (Q.x none).den ^ 3
  graph : ∀ i : I, (Q.z i).num ^ 2 * (Q.x none).den^3 * (Q.x (some i)).den^3 =
    (Q.x none).numerator A B * (Q.x (some i)).numerator A B * (Q.z i).den^2
  scale_ne : Q.scale.num ≠ 0

theorem identities (hu : Q.Regular U) : Q.Identities A B := by
  constructor
  · apply Polynomial.eq_of_infinite_eval_eq
    apply frequently_cofinite_iff_infinite.mp
    apply Eventually.frequently
    filter_upwards [hu.2] with t ht
    obtain ⟨v, _, hv⟩ := ht
    obtain ⟨hF, hs, hx, _⟩ := hv
    simp only [eval_mul, eval_pow, (Q.x none).numerator_at (hx none), hs.2, v.cleared,
      hF, Q.binary.evaluate, BinaryForm.branch]
    rw [show 2*g+2 = (g+1)*2 by omega, pow_mul]
    ring
  · intro i
    apply Polynomial.eq_of_infinite_eval_eq
    apply frequently_cofinite_iff_infinite.mp
    apply Eventually.frequently
    filter_upwards [hu.2] with t ht
    obtain ⟨v, _, _, _, hx, hz⟩ := ht
    simp only [eval_mul, eval_pow, (hz i).2, (Q.x none).numerator_at (hx none),
      (Q.x (some i)).numerator_at (hx (some i)), mul_pow, v.graph]
    ring
  · obtain ⟨t, v, _, _, hs, _⟩ := hu.2.exists
    intro h
    have hn := hs.2
    rw [h, eval_zero] at hn
    have hd : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
    exact mul_ne_zero (mul_ne_zero v.scale_ne (pow_ne_zero _ hd)) hs.1 hn.symm

end Presentation

end BeyondBox.TwistKummer
