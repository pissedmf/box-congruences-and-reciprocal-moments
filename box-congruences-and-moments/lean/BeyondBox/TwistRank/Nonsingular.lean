module

public import BeyondBox.TwistRank.Wronskian
public import BeyondBox.TwistRank.Pilots
public import BeyondBox.TwistRank.Triple
public import BeyondBox.TwistRank.Frobenius

/-!
# Nonsingularity of the four cubics and the good reduction tests
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistRank

def Cubic.discriminant (f : Cubic) :=
  f.a^2*f.b^2 - 4*f.b^3 - 4*f.a^3*f.c - 27*f.c^2 + 18*f.a*f.b*f.c

theorem Cubic.simple {f : Cubic} (h : f.discriminant ≠ 0)
    {K : Type*} [Field K] [CharZero K] (x : K) (hx : f.form x 1 = 0) :
    3*x^2+2*f.a*x+f.b ≠ 0 := by
  intro he
  have hb : (f.b : K) = -(3*x^2+2*f.a*x) := by linear_combination he
  have hc : (f.c : K) = 2*x^3+f.a*x^2 := by
    unfold form at hx
    rw [hb] at hx
    linear_combination hx
  apply h
  apply Int.cast_injective (α := K)
  unfold discriminant
  push_cast
  rw [hc,hb]
  ring

theorem Cubic.simple_rational {f : Cubic} (h : f.discriminant ≠ 0) : f.simpleRoots :=
  fun x hx => Cubic.simple h x hx

theorem pilot_discriminants :
    congruentCurve.discriminant ≠ 0 ∧ secondCurve.discriminant = -23 ∧
      longCurve.discriminant ≠ 0 ∧ longCurve.inverse.discriminant ≠ 0 := by decide

theorem good_reduction {l : ℕ} (h : GoodProbe l) :
    l.Prime ∧ (16*secondCurve.discriminant : ℤ) % (l : ℤ) ≠ 0 := by
  rcases h with rfl|rfl|rfl <;> decide

end BeyondBox.TwistRank
