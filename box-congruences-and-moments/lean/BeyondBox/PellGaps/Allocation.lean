module

public import BeyondBox.PellGaps.Anchor
public import Mathlib.Data.Finset.Powerset

/-!
# Applying every independent allocation to a common seed
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real

namespace Orbit
variable (P : Orbit)

def piece (plus : Bool) (h : ℕ) (S : Finset ℕ) (d : ℕ) : ℤ :=
  P.factor (if d ∈ S then !plus else plus) h d

def pieces (plus : Bool) (h L : ℕ) (S : Finset ℕ) : ℤ :=
  ∏ d ∈ L.divisors.erase 1, P.piece plus h S d

theorem piece_pos (plus : Bool) {h L : ℕ} (hh : 0 < h) (hL : Odd L) (S : Finset ℕ)
    {d : ℕ} (hd : d ∈ L.divisors.erase 1) : 0 < P.piece plus h S d :=
  P.factor_pos _ hh (hL.of_dvd_nat (Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)))

theorem pieces_pos (plus : Bool) {h L : ℕ} (hh : 0 < h) (hL : Odd L) (S : Finset ℕ) :
    0 < P.pieces plus h L S :=
  prod_pos fun _ hd ↦ P.piece_pos plus hh hL S hd

theorem pieces_product {h L : ℕ} (hh : 0 < h) (hL : Odd L) (S : Finset ℕ) :
    P.X h * P.Y h * (P.pieces true h L S * P.pieces false h L S) =
      P.X (h*L) * P.Y (h*L) := by
  have hp : P.pieces true h L S * P.pieces false h L S =
      (∏ d ∈ L.divisors.erase 1, P.factor true h d) *
        (∏ d ∈ L.divisors.erase 1, P.factor false h d) := by
    unfold pieces
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun d _ ↦ ?_
    by_cases hd : d ∈ S <;> simp [piece,hd,mul_comm]
  have hv (plus : Bool) := P.factor_product plus hh hL
  have hw (plus : Bool) :
      P.coord plus h * (∏ d ∈ L.divisors.erase 1, P.factor plus h d) = P.coord plus (h*L) := by
    rw [← P.factor_one, mul_prod_erase _ _ (Nat.one_mem_divisors.mpr hL.pos.ne')]
    exact hv plus
  rw [hp, mul_mul_mul_comm]
  exact congrArg₂ (· * ·) (hw true) (hw false)

theorem log_pieces (plus : Bool) {h L : ℕ} (hh : 0 < h) (hL : Odd L) (S : Finset ℕ) :
    log (P.pieces plus h L S) = ∑ d ∈ L.divisors.erase 1, log (P.piece plus h S d) := by
  rw [pieces, Int.cast_prod, log_prod]
  exact fun _ hd ↦ (Int.cast_pos.mpr (P.piece_pos plus hh hL S hd)).ne'

theorem pieces_difference {h L : ℕ} (hh : 0 < h) (hL : Odd L)
    {S : Finset ℕ} (hS : S ⊆ L.divisors.erase 1) :
    log (P.pieces true h L S) - log (P.pieces false h L S) =
      offset L.divisors S (P.z h) + P.tilt h 1 := by
  have hone : 1 ∉ S := fun h₁ ↦ notMem_erase 1 L.divisors (hS h₁)
  rw [P.log_pieces _ hh hL, P.log_pieces _ hh hL, ← sum_sub_distrib,
    ← offset_eq (P.tilt_eq hh hL) S,
    ← add_sum_erase _ _ (Nat.one_mem_divisors.mpr hL.pos.ne')]
  have ht : (choiceSign S 1 : ℝ) = -1 := by simp [choiceSign,hone]
  rw [ht, neg_one_mul, add_comm (-_), add_assoc, neg_add_cancel, add_zero]
  refine sum_congr rfl fun d hd ↦ ?_
  have hn := (mem_erase.mp hd).1
  by_cases hv : d ∈ S <;> simp [piece,tilt,choiceSign,hv,hn]

end Orbit

namespace Seed
variable {F : Shape} (A : Seed F)

def U (h L : ℕ) (S : Finset ℕ) := A.U₀ h * F.P.pieces true h L S
def V (h L : ℕ) (S : Finset ℕ) := A.V₀ h * F.P.pieces false h L S

theorem positive {m L : ℕ} (hm : Odd m) (hL : Odd L) (S : Finset ℕ) :
    0 < A.U (m*A.base) L S ∧ 0 < A.V (m*A.base) L S :=
  ⟨mul_pos (A.U_pos hm) (F.P.pieces_pos true (mul_pos hm.pos A.odd.pos) hL S),
   mul_pos (A.V_pos hm) (F.P.pieces_pos false (mul_pos hm.pos A.odd.pos) hL S)⟩

theorem product {m L : ℕ} (hm : Odd m) (hL : Odd L) (S : Finset ℕ) :
    4 * A.U (m*A.base) L S * A.V (m*A.base) L S = F.q (m*A.base*L) := by
  apply mul_right_cancel₀ F.hb.ne'
  rw [F.q_mul ((hm.mul A.odd).mul hL), U, V]
  let h := m*A.base
  have hh := mul_pos hm.pos A.odd.pos
  calc
    _ = 4 * (A.U₀ h * A.V₀ h * F.b) * (F.P.pieces true h L S * F.P.pieces false h L S) := by
      unfold h
      ring
    _ = _ := by
      rw [A.first_product hm]
      linear_combination 4 * F.a * F.P.pieces_product hh hL S

theorem ratio {m L : ℕ} (hm : Odd m) (hL : Odd L)
    {S : Finset ℕ} (hS : S ⊆ L.divisors.erase 1) :
    log (A.U (m*A.base) L S) - log (A.V (m*A.base) L S) =
      A.center + offset L.divisors S (F.P.z (m*A.base)) := by
  have hh := mul_pos hm.pos A.odd.pos
  rw [U, V, Int.cast_mul, Int.cast_mul,
    log_mul (Int.cast_pos.mpr (A.U_pos hm)).ne' (Int.cast_pos.mpr (F.P.pieces_pos _ hh hL S)).ne',
    log_mul (Int.cast_pos.mpr (A.V_pos hm)).ne' (Int.cast_pos.mpr (F.P.pieces_pos _ hh hL S)).ne']
  linarith [A.first_log hm,F.P.pieces_difference hh hL hS]

end Seed
end BeyondBox.PellGaps
