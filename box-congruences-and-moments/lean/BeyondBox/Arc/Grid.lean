module

public import BeyondBox.Statistics.Factor
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Every reduced fraction describes an integer grid on one full period
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Arc

variable {r : ℚ} {d i j : ℕ} {a z t : ℤ}

theorem reduced (r : ℚ) : IsCoprime r.num (r.den:ℤ) := by
  have h : Int.gcd r.num (r.den:ℤ) = 1 := by
    change r.num.natAbs.gcd (r.den:ℤ).natAbs = 1
    rw [Int.natAbs_natCast]; exact r.reduced
  have hh := Int.gcd_eq_gcd_ab r.num (r.den:ℤ)
  rw [h,Nat.cast_one] at hh
  refine ⟨r.num.gcdA r.den,r.num.gcdB r.den,?_⟩
  simpa only [mul_comm] using hh.symm

def grid (r : ℚ) (i : ℕ) (z : ℤ) := r.num * i - r.den * z

theorem inject (hi : i ∈ segmentN r.den) (hj : j ∈ segmentN r.den)
    (he : grid r i z = grid r j t) : i = j := by
  have h : (r.den:ℤ) ∣ r.num * ((i:ℤ) - j) := by
    refine ⟨z-t,?_⟩
    unfold grid at he
    linarith
  have hd := (reduced r).symm.dvd_of_dvd_mul_left h
  obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem onto (r : ℚ) (k : ℤ) :
    ∃ i ∈ segmentN r.den, ∃ z : ℤ, grid r i z = k := by
  obtain ⟨x,y,h⟩ := reduced r
  let u := x*k - 1
  let i := u % (r.den:ℤ) + 1
  have hd : 0 < (r.den:ℤ) := by exact_mod_cast r.den_pos
  have hp := Int.emod_nonneg u hd.ne'
  have hq := Int.emod_lt_of_pos u hd
  have hi : 1 ≤ i ∧ i ≤ (r.den:ℤ) := by unfold i; omega
  refine ⟨i.toNat,mem_Icc.mpr (by omega),-y*k-r.num*(u/r.den),?_⟩
  have he : i + (r.den:ℤ)*(u/r.den) = x*k := by
    have ht := Int.emod_add_mul_ediv u r.den
    change u % (r.den:ℤ) + 1 + _ = _
    dsimp only [u] at ht ⊢
    linarith
  rw [grid,Int.toNat_of_nonneg (show 0 ≤ i by omega)]
  linear_combination r.num * he + k * h

end Arc

end BeyondBox.Pairs
