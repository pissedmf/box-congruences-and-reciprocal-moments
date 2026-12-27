module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.GroupWithZero.Divisibility
public import Mathlib.Tactic.Ring

/-!
# Regularizing pulled-back ordinary and logarithmic differential rows
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereBands

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] {n : ℕ}

/-- Partial derivatives at the general point of a prime with local equation s.
Only Leibniz and the derivatives of s are needed. -/
structure LocalFrame (R K : Type*) [CommRing R] [Field K] (n : ℕ) where
  ι : R →+* K
  inj : Function.Injective ι
  s : R
  nonzero : s ≠ 0
  nonunit : ¬IsUnit s
  axis : Fin n
  D : Fin n → R → R
  mul : ∀ i x y, D i (x*y) = x * D i y + D i x * y
  tangent : ∀ i, i ≠ axis → D i s = 0

namespace LocalFrame

variable (L : LocalFrame R K n)

/-- Multiplication on the unique possibly polar column. -/
def scale (i : Fin n) := if i = L.axis then L.s else 1

omit [IsDomain R] in
theorem clears (a : ℕ) (g : R) (i : Fin n) :
    ∃ h : R, L.scale i * L.D i (L.s ^ a * g) = L.s ^ a * h := by
  induction a with
  | zero => exact ⟨L.scale i * L.D i g, by simp⟩
  | succ a ih =>
    obtain ⟨h, hh⟩ := ih
    have hs : ∃ c : R, L.scale i * L.D i L.s = L.s * c := by
      by_cases hi : i = L.axis
      · exact ⟨L.D i L.s, by simp [scale, hi]⟩
      exact ⟨0, by rw [L.tangent i hi, mul_zero, mul_zero]⟩
    obtain ⟨c, hc⟩ := hs
    refine ⟨h + c * g, ?_⟩
    rw [pow_succ', mul_assoc L.s, L.mul, mul_add, mul_left_comm (L.scale i) L.s,
      hh, ← mul_assoc (L.scale i) (L.D i L.s), hc]
    ring

/-- A difference row is an ordinary differential of a function in (s^e). -/
def Difference (e : ℕ) (v : Fin n → K) : Prop :=
  ∃ g : R, ∀ i, v i = L.ι (L.D i (L.s ^ e * g))

/-- Other rows are regular differentials or logarithmic differentials.
The representation s^a u is taken at a general point of the divisor. -/
def Auxiliary (v : Fin n → K) : Prop :=
  (∃ g : R, ∀ i, v i = L.ι (L.D i g)) ∨
    ∃ (a : ℕ) (u : Rˣ), ∀ i,
      v i = L.ι (L.D i (L.s ^ a * ↑u)) / L.ι (L.s ^ a * ↑u)

omit [IsDomain R] in
theorem difference_entry {e : ℕ} {v : Fin n → K} (h : L.Difference e v) (i : Fin n) :
    ∃ z : R, L.ι (L.scale i) * v i = L.ι (L.s ^ e * z) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨z, hz⟩ := L.clears e g i
  exact ⟨z, by rw [hg, ← map_mul, hz]⟩

theorem auxiliary_entry {v : Fin n → K} (h : L.Auxiliary v) (i : Fin n) :
    ∃ z : R, L.ι (L.scale i) * v i = L.ι z := by
  rcases h with ⟨g, hg⟩ | ⟨a, u, hu⟩
  · exact ⟨L.scale i * L.D i g, by rw [hg, map_mul]⟩
  obtain ⟨z, hz⟩ := L.clears a (↑u) i
  have hn : L.ι (L.s ^ a * ↑u) ≠ 0 :=
    fun he => (mul_ne_zero (pow_ne_zero a L.nonzero) u.ne_zero)
      (L.inj (he.trans (map_zero L.ι).symm))
  refine ⟨z * ↑(u⁻¹), ?_⟩
  rw [hu, ← mul_div_assoc, div_eq_iff hn, ← map_mul, ← map_mul, hz]
  congr 1
  rw [mul_mul_mul_comm, Units.inv_mul, mul_one, mul_comm]

end LocalFrame

end BeyondBox.SphereBands
