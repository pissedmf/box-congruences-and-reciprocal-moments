module

public import BeyondBox.Hyperbola.Inclusion

/-!
# Reducing a nonunit residue to a unit residue
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

def congr (a h : ℤ) (q : ℕ) (p : ℕ × ℕ) := (q:ℤ) ∣ a*p.1*p.2-h

def common (h : ℤ) (q : ℕ) := h.gcd (q:ℤ)

theorem left_dvd (h : ℤ) (q : ℕ) : (common h q:ℤ) ∣ h := Int.gcd_dvd_left _ _

theorem right_dvd (h : ℤ) (q : ℕ) : common h q ∣ q := by
  unfold common
  exact_mod_cast Int.gcd_dvd_right h (q:ℤ)

theorem common_pos (h : ℤ) (hq : 0 < q) : 0 < common h q :=
  Nat.pos_of_dvd_of_pos (right_dvd _ _) hq

theorem quotient_pos (hq : 0 < q) (hd : d ∣ q) : 0 < q/d :=
  Nat.div_pos (Nat.le_of_dvd hq hd) (Nat.pos_of_dvd_of_pos hd hq)

theorem reduced_unit (hq : 0 < q) (hd : d = common h q) :
    IsCoprime (h/d) ((q/d:ℕ):ℤ) := by
  have hp := common_pos h hq
  subst d
  rw [Int.isCoprime_iff_gcd_eq_one]
  apply Nat.mul_left_cancel hp
  rw [mul_one,Int.natCast_ediv]
  conv_lhs => lhs; rw [← Int.natAbs_natCast (common h q)]
  rw [← Int.gcd_mul_left,Int.mul_ediv_cancel' (left_dvd h q),
    Int.mul_ediv_cancel' (by exact_mod_cast right_dvd h q : (common h q:ℤ) ∣ q)]
  rfl

theorem divides (ha : IsCoprime a (q:ℤ)) (hw : congr a h q (u,v)) :
    common h q ∣ u*v := by
  have hd : (common h q:ℤ) ∣ q := by exact_mod_cast right_dvd h q
  have he : (common h q:ℤ) ∣ a * ((u:ℤ)*v) := by
    rw [← mul_assoc]
    exact (dvd_sub_left (left_dvd h q)).mp (hd.trans hw)
  exact_mod_cast (ha.of_isCoprime_of_dvd_right hd).symm.dvd_of_dvd_mul_left he

theorem pull (a : ℤ) (hd : d = common h q) (hq : 0 < q) (hj : j ∣ d)
    (b u v : ℕ) :
    congr a h q (j*b*u,d/j*v) ↔ congr (a*b) (h/d) (q/d) (u,v) := by
  have hr : d ∣ q := hd ▸ right_dvd h q
  have hs : (d:ℤ) ∣ h := hd ▸ left_dvd h q
  have hp : (d:ℤ) ≠ 0 := by exact_mod_cast (hd.symm ▸ common_pos h hq : 0 < d).ne'
  have eq : a * ((j*b*u:ℕ):ℤ) * ((d/j*v:ℕ):ℤ) - h =
      d * (a*b*u*v - h/d) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_sub,Int.mul_ediv_cancel' hs]
    have he : (j:ℤ) * ((d/j:ℕ):ℤ) = d := by exact_mod_cast Nat.mul_div_cancel' hj
    linear_combination a*b*u*v * he
  have he : (d:ℤ) * ((q/d:ℕ):ℤ) = q := by exact_mod_cast Nat.mul_div_cancel' hr
  simp only [congr,eq]
  rw [← mul_dvd_mul_iff_left hp (b:=((q/d:ℕ):ℤ)),he]

end Hyperbola

end BeyondBox.Pairs
