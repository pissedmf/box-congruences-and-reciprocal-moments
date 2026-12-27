module

public import BeyondBox.SquareAlgebra.Example
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integral generators in the explicit quintic
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

open Polynomial

variable {L : Type*} [Field L] [CharZero L]

def a₇ (y : L) : L := (y^4 - 2*y^3 + 2*y) / 7

def a₁₁ (y : L) : L := (y^3 - 4*y^2 - y + 2) / 11

def b (y : L) : L := 2*a₇ y - 3*y*a₁₁ y

theorem b_eq (y : L) : b y = (y^4 + 40*y^3 + 21*y^2 + 2*y) / 77 := by
  unfold b a₇ a₁₁
  ring

def witness₇ : ℤ[X] :=
  X^5 - 399485*X^4 + 49028074126*X^3 - 1918542759384111*X^2 +
    2228377654605756483*X - 272944606936927223925

def witness₁₁ : ℤ[X] :=
  X^5 + 4765*X^4 - 1575920*X^3 - 17690583913*X^2 + 1013084195229*X - 6210589970653

omit [CharZero L] in
theorem y_integral {y : L} (h : g y = 0) : IsIntegral ℤ y := by
  refine ⟨G, G_monic, ?_⟩
  simpa [G, g, map_ofNat] using h

set_option maxHeartbeats 2200000 in
theorem a₁₁_integral {y : L} (h : g y = 0) : IsIntegral ℤ (a₁₁ y) := by
  refine ⟨witness₁₁, by unfold witness₁₁; monicity!, ?_⟩
  have e : (11 : L)^5 * aeval (a₁₁ y) witness₁₁ =
      g y * (y^10 - 39*y^9 + 2184*y^8 - 26670*y^7 + 1569612*y^6 - 13348788*y^5 +
        788319561*y^4 + 5100582733*y^3 + 64859169936*y^2 + 145186083374*y +
        577107053021) := by
    simp [witness₁₁, g, a₁₁, map_ofNat]
    ring
  rw [h, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

set_option maxHeartbeats 2200000 in
theorem a₇_integral {y : L} (h : g y = 0) : IsIntegral ℤ (a₇ y) := by
  refine ⟨witness₇, by unfold witness₇; monicity!, ?_⟩
  have e : (7 : L)^5 * aeval (a₇ y) witness₇ =
      g y * (y^15 - 29*y^14 + 1879*y^13 - 59930*y^12 - 17763*y^11 - 16479206*y^10 -
        1363397152*y^9 + 31500180266*y^8 - 263239325085*y^7 + 19694099403066*y^6 +
        245530733626758*y^5 + 2405812266206755*y^4 + 29882635198022063*y^3 +
        129516555843578442*y^2 + 638386128539889093*y + 2727458126128653687) := by
    simp [witness₇, g, a₇, map_ofNat]
    ring
  rw [h, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

theorem b_integral {y : L} (h : g y = 0) : IsIntegral ℤ (b y) := by
  have h₁ : IsIntegral ℤ (1 : L) := isIntegral_one
  rw [b, show (2 : L) = 1 + 1 by ring, show (3 : L) = 1 + 1 + 1 by ring]
  exact ((h₁.add h₁).mul (a₇_integral h)).sub
    ((((h₁.add h₁).add h₁).mul (y_integral h)).mul (a₁₁_integral h))

end BeyondBox.SquareAlgebra.Example
