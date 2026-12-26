module

public import BeyondBox.Hyperbola.Contrast

/-!
# The cost of one term in the divisor expansion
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

theorem square_root (r : Range Z C q) (hd : d ∣ q) (he : (d:ℝ) ≤ Z^110) :
    d * √((q/d:ℕ):ℝ) ≤ Z^156 := by
  have hz := zero_le_one.trans r.one
  have hp : (0:ℝ)< d := by exact_mod_cast Nat.pos_of_dvd_of_pos hd r.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),Nat.cast_div_charZero hd,
    show (d:ℝ)^2 * (q/d) = d*q by field_simp,
    ← pow_mul,show 156*2 = 110+202 by rfl,pow_add]
  gcongr
  exact r.hi

def Supply (Z : ℝ) :=
  ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Z^202 →
    ∀ a h : ℤ, IsCoprime h (m:ℤ) → ∃ D, Local Z m a h D

theorem term (hu : Supply Z) (r : Range Z C q) (hd : d = common h q)
    (he : (d:ℝ) ≤ Z^110) (a : ℤ)
    (hx : 0 ≤ x) (hX : x ≤ X) (ht : X ≤ C*Z^200)
    (hy : 0 ≤ y) (hY : y ≤ Y) (hv : Y ≤ C*Z^200)
    (hj : j ∈ d.divisors) (hb : b ∈ (d/j).divisors) :
    |mu b*count (a*b) (h/d) (q/d) (x/(j*b:ℕ)) (X/(j*b:ℕ)) (y/(d/j:ℕ)) (Y/(d/j:ℕ)) -
     ((X-x)/q*((Y-y)/q))*(mu b*count (a*b) (h/d) (q/d) (0/(j*b:ℕ)) (q/(j*b:ℕ):ℝ)
       (0/(d/j:ℕ)) (q/(d/j:ℕ):ℝ))| ≤ 8*C^2*Z^159 := by
  have hz := zero_le_one.trans r.one
  have hdq : d ∣ q := by rw [hd]; exact right_dvd _ _
  have hl := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_le_self q d)).trans r.hi
  obtain ⟨D,hD⟩ := hu _ (quotient_pos r.pos hdq) hl (a*b) _ (reduced_unit r.pos hd)
  have hj' := Nat.dvd_of_mem_divisors hj
  have hb' := Nat.pos_of_mem_divisors hb
  have hm := (Nat.dvd_div_iff_mul_dvd hj').mp (Nat.dvd_of_mem_divisors hb)
  have h₁ : d ≤ j*b*(d/j) := by
    calc
      d = j*(d/j) := (Nat.mul_div_cancel' hj').symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hb')
  have h₂ : d ≤ d/j*j := (Nat.div_mul_cancel hj').symm.le
  have hh := contrast hD r hdq hm (Nat.div_dvd_of_dvd hj') h₁ h₂ hx hX ht hy hY hv
  rw [zero_div,zero_div,mul_left_comm _ (mu b),← mul_sub,abs_mul]
  refine le_trans (mul_le_mul (mu_le b) hh (abs_nonneg _) zero_le_one) ?_
  unfold factor
  have hi := mul_le_mul_of_nonneg_left (square_root r hdq he)
    (show 0 ≤ 8*C^2*Z^3 by positivity)
  have hjc : ((d/j:ℕ):ℝ)*j = d := by exact_mod_cast Nat.div_mul_cancel hj'
  rw [← hjc] at hi
  linarith only [hi]

end Hyperbola

end BeyondBox.Pairs
