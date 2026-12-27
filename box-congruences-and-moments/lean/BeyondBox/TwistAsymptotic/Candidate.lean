module

public import BeyondBox.TwistAsymptotic.Point
public import BeyondBox.TwistAsymptotic.Resonance
public import BeyondBox.TwistDirections.Sieve
public import Mathlib.Tactic.Ext

/-!
# The arithmetic of a surviving crossing record
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- An output of the denominator-square construction. -/
@[ext] structure Candidate (A B : ℤ) where
  a : ℕ
  b : ℕ
  j : ℕ
  u : ℕ
  q : ℕ
  e : ℕ
  u_pos : 0 < u
  q_pos : 0 < q
  primitive : a.Coprime b
  j_free : Squarefree j
  e_free : Squarefree e
  denominator : b = j * u ^ 2
  numerator : binary A B a b = (e : ℤ) * (q : ℤ) ^ 2

namespace Candidate

variable {A B : ℤ}

def x (p : Candidate A B) : ℚ := (p.a : ℚ) / p.b
def d (p : Candidate A B) : ℕ := p.j * p.e

theorem b_pos (p : Candidate A B) : 0 < p.b := by
  rw [p.denominator]
  exact mul_pos (Nat.pos_of_ne_zero p.j_free.ne_zero) (pow_pos p.u_pos _)

theorem squarefree (p : Candidate A B) : Squarefree p.d := by
  refine Nat.squarefree_mul_iff.mpr ⟨?_, p.j_free, p.e_free⟩
  let g := p.j.gcd p.e
  have hb : g ∣ p.b := by
    rw [p.denominator]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have he : (g : ℤ) ∣ p.e := by exact_mod_cast (Nat.gcd_dvd_right p.j p.e)
  have hb' : (g : ℤ) ∣ p.b := by exact_mod_cast hb
  have ha : (g : ℤ) ∣ (p.a : ℤ) ^ 3 := by
    rw [show (p.a : ℤ) ^ 3 = binary A B p.a p.b -
      (p.b : ℤ) * (A * p.a * p.b + B * (p.b : ℤ) ^ 2) by unfold binary; ring, p.numerator]
    exact dvd_sub (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left hb' _)
  have ha' : g ∣ p.a ^ 3 := by exact_mod_cast ha
  have hu := Nat.Coprime.of_dvd_left hb p.primitive.symm
  rw [pow_succ, pow_succ, pow_succ, pow_zero] at ha'
  have hg : g ∣ 1 := hu.dvd_of_dvd_mul_right (hu.dvd_of_dvd_mul_right
    (hu.dvd_of_dvd_mul_right ha'))
  exact Nat.dvd_one.mp hg

theorem on_twist (p : Candidate A B) :
    ∃ y : ℚ, (p.d : ℚ) * y ^ 2 = cubic A B p.x := by
  have hb : (p.b : ℚ) ≠ 0 := by exact_mod_cast p.b_pos.ne'
  have hc : (p.a : ℚ) ^ 3 + A * (p.a : ℚ) * (p.b : ℚ) ^ 2 + B * (p.b : ℚ) ^ 3 =
      (p.e : ℚ) * (p.q : ℚ) ^ 2 := by
    have he := p.numerator
    unfold binary at he
    exact_mod_cast he
  have hq : quartic A B p.a p.b = (p.d : ℚ) * ((p.u : ℚ) * p.q) ^ 2 := by
    rw [quartic, hc, p.denominator, d]
    push_cast
    ring
  have he := quartic_scale A B p.x 1 (p.b : ℚ)
  rw [show (p.b : ℚ) * p.x = p.a by exact mul_div_cancel₀ _ hb, mul_one, hq,
    show quartic A B p.x 1 = cubic A B p.x by simp [quartic, cubic]] at he
  refine ⟨(p.u : ℚ) * p.q / (p.b : ℚ) ^ 2, ?_⟩
  rw [div_pow, ← mul_div_assoc, div_eq_iff (by positivity)]
  exact he.trans (by ring)

private theorem primitive_eq {p r : Candidate A B} (h : p.x = r.x) :
    p.a = r.a ∧ p.b = r.b := by
  have he : p.a * r.b = r.a * p.b := by
    unfold x at h
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast p.b_pos.ne')
      (by exact_mod_cast r.b_pos.ne')).mp h
  have hb : p.b = r.b := by
    apply Nat.dvd_antisymm
    · exact p.primitive.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left _ _)
    · exact r.primitive.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
  rw [hb] at he
  exact ⟨Nat.eq_of_mul_eq_mul_right r.b_pos he, hb⟩

private theorem split_unique {m n j k : ℕ} (hj : Squarefree j) (hk : Squarefree k)
    (hm : 0 < m) (hn : 0 < n) (he : j * m ^ 2 = k * n ^ 2) :
    j = k ∧ m = n := by
  have hmn : m = n := by
    apply Nat.dvd_antisymm
    · rw [← TwistDirections.square_divisibility hk hn hm, ← he]
      exact dvd_mul_left _ _
    · rw [← TwistDirections.square_divisibility hj hm hn, he]
      exact dvd_mul_left _ _
  rw [hmn] at he
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hn 2) he, hmn⟩

/-- No distinct surviving records have the same rational direction.
This uses primitivity and both exact squarefree decompositions. -/
theorem x_injective : Function.Injective (x (A := A) (B := B)) := by
  intro p r he
  obtain ⟨ha, hb⟩ := primitive_eq he
  have hd := p.denominator.symm.trans (hb.trans r.denominator)
  obtain ⟨hj, hu⟩ := split_unique p.j_free r.j_free p.u_pos r.u_pos hd
  have hn : p.e * p.q ^ 2 = r.e * r.q ^ 2 := by
    have h := p.numerator
    rw [ha, hb, r.numerator] at h
    exact_mod_cast h.symm
  obtain ⟨he', hq⟩ := split_unique p.e_free r.e_free p.q_pos r.q_pos hn
  exact Candidate.ext ha hb hj hu hq he'

end Candidate
end BeyondBox.TwistAsymptotic
