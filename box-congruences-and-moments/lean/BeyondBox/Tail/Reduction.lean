module

public import BeyondBox.Tail.Uniform

/-!
# Dividing the row and the approximating numerator by their gcd
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

variable {E F k K u c : ℝ} {n i : ℕ} {S : Finset ℕ}

def factor (i : ℕ) (b : ℚ) := i.gcd b.num.natAbs

def reduce (i : ℕ) (b : ℚ) : Point :=
  ⟨i/factor i b,b.den,b.num/factor i b⟩

theorem recover_row (i : ℕ) (b : ℚ) : (reduce i b).x * factor i b = i :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem primitive (hi : 0 < i) (b : ℚ) :
    (reduce i b).mul.Coprime (reduce i b).z.natAbs := by
  have h : (factor i b:ℤ) ∣ b.num := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  simp only [Point.mul,reduce,Int.natAbs_ediv_of_dvd h,Int.natAbs_natCast]
  exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hi)).mul_left
    (b.reduced.symm.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))

theorem cleared (i : ℕ) (b : ℚ) (α : ℝ) :
    Point.residual α (reduce i b) * factor i b = α*i*b.den-b.num := by
  have hx := recover_row i b
  have hz : (reduce i b).z * (factor i b:ℤ) = b.num :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  rw [Point.residual,Point.mul,Nat.cast_mul,sub_mul,← Int.cast_natCast (R:=ℝ) (factor i b),
    ← Int.cast_mul,hz,Int.cast_natCast]
  rw [show ((reduce i b).y:ℝ) = b.den from rfl]
  conv => rhs; lhs; lhs; rhs; rw [← hx,Nat.cast_mul]
  ring

theorem reduced_point (hi : 0 < i) (ha : (i:ℝ) ≤ A) (hc : c ≤ C) (hx : 0 < X)
    (he : 0 < E) (hf : 0 < F) {b : ℚ} (hd : b.den ≤ B/E)
    (hb : |(r:ℝ)*i*b.den-b.num| ≤ c/X/E) (hh : F ≤ factor i b) :
    In (r:ℝ) (A/F) (B/E) (gap C X (E*F)) (reduce i b) := by
  have hu := (recover_row i b).symm ▸ hi
  refine ⟨Nat.pos_of_mul_pos_right hu,b.den_pos,?_,hd,?_,primitive hi b⟩
  · rw [le_div_iff₀ hf]
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
    rwa [← Nat.cast_mul,recover_row]
  rw [gap,← mul_assoc,div_mul_eq_div_div,div_mul_eq_div_div,le_div_iff₀ hf]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (factor i b)),← abs_mul,cleared]
  exact hb.trans (by gcongr)

end Tail

end BeyondBox.Pairs
