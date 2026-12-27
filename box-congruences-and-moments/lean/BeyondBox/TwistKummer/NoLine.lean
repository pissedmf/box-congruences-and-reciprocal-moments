module

public import BeyondBox.TwistKummer.Gradient
public import BeyondBox.TwistKummer.Clear
public import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# A direct obstruction to a rational section over the line
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistKummer

namespace Quartic

variable {a b : ℚ} {p q : ℚ[X]} {m : ℕ}

theorem bracket_bound (hm : 0 < m) {r : ℚ[X]} (hr : r.natDegree ≤ m) (F : ℚ[X]) :
    (bracket r F).natDegree < m + F.natDegree := by
  have hr' : (derivative r).natDegree < m := by
    by_cases h : r.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h, derivative_C, natDegree_zero]
      exact hm
    · exact (natDegree_derivative_lt h).trans_le hr
  refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · by_cases h : F.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h, derivative_C, mul_zero, natDegree_zero]
      omega
    · exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hr (natDegree_derivative_lt h))
  · have hc : natDegree (4 : ℚ[X]) = 0 := by simp
    have h := natDegree_mul_le (p := (4:ℚ[X])) (q := derivative r)
    exact natDegree_mul_le.trans_lt (Nat.add_lt_add_right (by omega) _)

/-- A square divisor of the evaluated branch polynomial divides the
Wronskian, including at poles of the rational coordinate. -/
theorem root_dvd_wr (ha : disc a b ≠ 0) (hc : IsCoprime p q) {L : ℚ[X]}
    (h : L^2 ∣ form a b p q) : L ∣ wr p q := by
  have hd : L ∣ derivative (form a b p q) := by
    simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
  have hl := (dvd_pow_self L (by decide : (2:ℕ) ≠ 0)).trans h
  have hb (r : ℚ[X]) : L ∣ bracket r (form a b p q) :=
    dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hl _)
  have hh (r : ℚ[X]) (hr : r = p ∨ r = q) : L ∣ r^5 * wr p q := by
    obtain ⟨u, v, _, _, he⟩ := relation a b p q (le_max_left _ _) (le_max_right _ _) r hr
    have hu := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
    apply (associated_unit_mul_left _ _ hu).dvd_iff_dvd_right.mp
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right (hb q) _) (dvd_mul_of_dvd_right (hb p) _)
  obtain ⟨u, v, he⟩ := (show IsCoprime (p^5) (q^5) from hc.pow)
  have hw : wr p q = u * (p^5 * wr p q) + v * (q^5 * wr p q) := by
    rw [← mul_assoc, ← mul_assoc v, ← add_mul, he, one_mul]
  rw [hw]
  exact dvd_add (dvd_mul_of_dvd_right (hh p (.inl rfl)) _)
    (dvd_mul_of_dvd_right (hh q (.inr rfl)) _)

/-- Using both partial derivatives controls a branch at infinity
without changing affine coordinates. -/
theorem wr_degree (ha : disc a b ≠ 0) (hc : IsCoprime p q)
    (hm : 0 < max p.natDegree q.natDegree) :
    2 * max p.natDegree q.natDegree + (wr p q).natDegree < (form a b p q).natDegree := by
  let n := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ n := le_max_left _ _
  have hq : q.natDegree ≤ n := le_max_right _ _
  have hmax : ∃ r : ℚ[X], (r = p ∨ r = q) ∧ r.natDegree = n := by
    rcases le_total p.natDegree q.natDegree with h | h
    · exact ⟨q, .inr rfl, (max_eq_right h).symm⟩
    · exact ⟨p, .inl rfl, (max_eq_left h).symm⟩
  obtain ⟨r, hr, he⟩ := hmax
  have hn : r ≠ 0 := by
    intro hz
    have hh : 0 < n := hm
    rw [hz, natDegree_zero] at he
    omega
  obtain ⟨u, v, hu, hv, hid⟩ := relation a b p q hp hq r hr
  have hlt : (C (disc a b) * (r^5 * wr p q)).natDegree <
      2*n + (n + (form a b p q).natDegree) := by
    rw [hid]
    exact (natDegree_sub_le _ _).trans_lt (max_lt
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hu (bracket_bound hm hq _)))
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hv (bracket_bound hm hp _))))
  rw [natDegree_C_mul ha, natDegree_mul (pow_ne_zero 5 hn) (wr_ne p q hc hm),
    natDegree_pow, he] at hlt
  change 2*n + _ < _
  omega

end Quartic

/-- No geometric non-rationality input is needed for the square-clearing
step. The separability discriminant of the original cubic suffices. -/
theorem no_line_of_discriminant {A B : ℤ} (h : 4*A^3 + 27*B^2 ≠ 0) : NoLine A B := by
  intro r hc hm L c he
  have ha : Quartic.disc (A:ℚ) (B:ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast h)
  have hd := Quartic.root_dvd_wr ha hc
    (L := L) (show L^2 ∣ Quartic.form (A:ℚ) (B:ℚ) r.num r.den from ⟨C c, he.symm⟩)
  have hdeg := natDegree_le_of_dvd hd (Quartic.wr_ne _ _ hc hm)
  have hlt := Quartic.wr_degree ha hc hm
  have h₁ := Quartic.form_bound (A:ℚ) (B:ℚ) r.num r.den
    (le_max_left _ _) (le_max_right _ _)
  have h₂ : (Quartic.form (A:ℚ) (B:ℚ) r.num r.den).natDegree ≤ 2 * L.natDegree := by
    unfold Quartic.form
    rw [← he]
    exact natDegree_mul_le.trans (by rw [natDegree_pow, natDegree_C, add_zero])
  omega

end BeyondBox.TwistKummer
