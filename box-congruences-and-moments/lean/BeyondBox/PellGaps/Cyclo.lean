module

public import BeyondBox.PellGaps.Order
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Integral cyclotomic factorizations of both Pell coordinates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

namespace Orbit
variable (P : Orbit)

def coord (plus : Bool) (n : ℕ) : ℤ := if plus then P.X n else P.Y n
def mass (plus : Bool) : ℝ := if plus then 2 else 2 * P.s

theorem coord_pos (plus : Bool) {n : ℕ} (hn : 0 < n) : 0 < P.coord plus n := by
  cases plus
  · exact P.Y_pos hn
  · exact P.X_pos _

theorem mass_pos (plus : Bool) : 0 < P.mass plus := by
  cases plus
  · exact mul_pos (by norm_num) P.s_pos
  · exact two_pos

theorem raw_product (plus : Bool) {h n : ℕ} (hh : 0 < h) (hn : Odd n) :
    |∏ d ∈ n.divisors, P.raw plus h d| = P.mass plus * P.coord plus (h*n) := by
  rw [P.prod_raw plus h hn.pos, inv_pow, ← pow_mul]
  have he := pow_pos P.E_pos (h*n)
  have hx := Int.cast_pos (R := ℝ) |>.mpr (P.X_pos (h*n))
  have hy := Int.cast_pos (R := ℝ) |>.mpr (P.Y_pos (mul_pos hh hn.pos))
  have hs := P.s_pos
  have sq : ((P.E ^ h)^2)^n = (P.E ^ (h*n))^2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  cases plus
  · simp only [point, Bool.false_eq_true, ite_false, coord, mass]
    rw [sq, show (P.E ^ (h*n))⁻¹ * ((P.E ^ (h*n)) ^ 2 - 1) =
        P.E ^ (h*n) - (P.E ^ (h*n))⁻¹ by field_simp,
        P.inverse, P.power]
    rw [show (P.X (h*n) : ℝ) + P.s * P.Y (h*n) - (P.X (h*n) - P.s * P.Y (h*n)) =
        2 * P.s * P.Y (h*n) by ring, abs_of_pos (by positivity)]
  · simp only [point, ite_true, coord, mass]
    rw [hn.neg_pow, sq, show (P.E ^ (h*n))⁻¹ * (-(P.E ^ (h*n)) ^ 2 - 1) =
        -(P.E ^ (h*n) + (P.E ^ (h*n))⁻¹) by field_simp; ring,
        abs_neg, P.inverse, P.power]
    rw [show (P.X (h*n) : ℝ) + P.s * P.Y (h*n) + (P.X (h*n) - P.s * P.Y (h*n)) =
        2 * P.X (h*n) by ring, abs_of_pos (by positivity)]

def part (plus : Bool) (h d : ℕ) : ℝ :=
  if d = 1 then P.coord plus h else |P.raw plus h d|

theorem part_product (plus : Bool) {h n : ℕ} (hh : 0 < h) (hn : Odd n) :
    ∏ d ∈ n.divisors, P.part plus h d = P.coord plus (h*n) := by
  have hone := P.raw_product plus hh (odd_one : Odd 1)
  simp only [Nat.divisors_one, prod_singleton, mul_one] at hone
  have hv := P.raw_product plus hh hn
  rw [abs_prod] at hv
  have hi := Nat.one_mem_divisors.mpr hn.pos.ne'
  apply mul_left_cancel₀ (P.mass_pos plus).ne'
  rw [← hv, ← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun d ↦ |P.raw plus h d|) hi,
    hone, ← mul_assoc]
  have hc : P.part plus h 1 = P.coord plus h := by simp [part]
  rw [hc]
  congr 1
  exact prod_congr rfl fun d hd ↦ ite_eq_right (mem_erase.mp hd).1

def factor (plus : Bool) (h d : ℕ) : ℤ := ⌊P.part plus h d⌋

theorem part_eq (plus : Bool) {h n : ℕ} (hh : 0 < h) (hn : Odd n) :
    P.part plus h n = P.factor plus h n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hi := n.mem_divisors_self hn.pos.ne'
    have hv := P.part_product plus hh hn
    rw [← mul_prod_erase _ _ hi] at hv
    have ht : ∏ d ∈ n.divisors.erase n, P.part plus h d =
        ((∏ d ∈ n.divisors.erase n, P.factor plus h d : ℤ) : ℝ) := by
      rw [Int.cast_prod]
      refine prod_congr rfl fun d hd ↦ ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp hd
      have hdv := Nat.dvd_of_mem_divisors hm
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hn.pos hdv) hne) (hn.of_dvd_nat hdv)
    rw [ht] at hv
    have hu : (∏ d ∈ n.divisors.erase n, P.factor plus h d) ≠ 0 := by
      intro hu
      rw [hu, Int.cast_zero, mul_zero] at hv
      exact (Int.cast_pos.mpr (P.coord_pos plus (mul_pos hh hn.pos))).ne hv
    have hm : P.inOrder (P.part plus h n) := by
      unfold part
      split
      · exact P.inOrder_int _
      · exact P.inOrder_abs (P.raw_inOrder _ _ _)
    obtain ⟨a,ha⟩ := P.inOrder_rational hm hu hv
    simp [factor,ha]

theorem factor_product (plus : Bool) {h n : ℕ} (hh : 0 < h) (hn : Odd n) :
    ∏ d ∈ n.divisors, P.factor plus h d = P.coord plus (h*n) := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_prod, ← P.part_product plus hh hn]
  exact prod_congr rfl fun _ hd ↦ (P.part_eq plus hh (hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd))).symm

theorem factor_pos (plus : Bool) {h n : ℕ} (hh : 0 < h) (hn : Odd n) :
    0 < P.factor plus h n := by
  have hne : P.factor plus h n ≠ 0 := by
    intro he
    have hv := P.factor_product plus hh hn
    rw [prod_eq_zero (n.mem_divisors_self hn.pos.ne') he] at hv
    exact (P.coord_pos plus (mul_pos hh hn.pos)).ne hv
  apply lt_of_le_of_ne _ hne.symm
  have hn' : (0 : ℝ) ≤ (P.factor plus h n : ℝ) := by
    rw [← P.part_eq plus hh hn, part]
    split
    · exact (Int.cast_pos.mpr (P.coord_pos plus hh)).le
    · exact abs_nonneg _
  exact_mod_cast hn'

@[simp] theorem factor_one (plus : Bool) (h : ℕ) : P.factor plus h 1 = P.coord plus h := by
  simp [factor,part]

end Orbit
end BeyondBox.PellGaps
