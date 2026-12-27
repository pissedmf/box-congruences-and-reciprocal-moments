module

public import BeyondBox.TwistDirections.Sieve
public import BeyondBox.TwistDirections.Local

/-!
# Divisibility from the shortest vector in a projective span
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

def quartic {R : Type*} [CommRing R] (A B : R) (v : R × R) : R :=
  v.2 * (v.1^3 + A*v.1*v.2^2 + B*v.2^3)

private def same {R : Type*} [CommRing R] (e x y : R) := e*x = e*y

section
variable {R : Type*} [CommRing R] {e x y u v : R}

private theorem same.mul (hx : same e x y) (hu : same e u v) : same e (x*u) (y*v) := by
  unfold same at *
  linear_combination u * hx + y * hu

private theorem same.add (hx : same e x y) (hu : same e u v) : same e (x+u) (y+v) := by
  unfold same at *
  linear_combination hx + hu

private theorem same.pow (hx : same e x y) (n : ℕ) : same e (x^n) (y^n) := by
  induction n with
  | zero => simp [same]
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hx

private theorem same.self (e x : R) : same e x x := rfl

end

/-- Zero divisors in the residue ring prevent cancellation of the content e.
Keeping one copy of e throughout the polynomial calculation is sufficient. -/
theorem quartic_in_span {q : ℕ} (A B : ZMod q) (r v : ZMod q × ZMod q)
    (e c : ZMod q) (hr : primitiveMod r) (hQ : quartic A B r = 0)
    (h1 : e*v.1 = c*r.1) (h2 : e*v.2 = c*r.2) : e * quartic A B v = 0 := by
  obtain ⟨a,b,h⟩ := hr
  let t := a*v.1+b*v.2
  have ht : e*t = c := by
    unfold t
    linear_combination a*h1 + b*h2 + c*h
  have hx : same e v.1 (t*r.1) := by unfold same; rw [← mul_assoc,ht,h1]
  have hy : same e v.2 (t*r.2) := by unfold same; rw [← mul_assoc,ht,h2]
  have he : same e (quartic A B v) (quartic A B (t*r.1,t*r.2)) :=
    hy.mul (((hx.pow 3).add (((same.self e A).mul hx).mul (hy.pow 2))).add
      ((same.self e B).mul (hy.pow 3)))
  have hf : quartic A B (t*r.1,t*r.2) = t^4 * quartic A B r := by unfold quartic; ring
  unfold same at he
  rw [he,hf,hQ,mul_zero,mul_zero]

theorem content_divides {u e d s : ℕ} (hu : 0 < u) (he : 0 < e)
    (hd : Squarefree d) (hs : 0 < s) (h : u^2 ∣ e*(d*s^2)) :
    u ∣ e*s := by
  rw [← square_divisibility hd (mul_pos he hs) hu]
  have h' := dvd_mul_of_dvd_right h e
  convert h' using 1
  ring

theorem content_weight {u e d s : ℕ} (hu : 0 < u) (he : 0 < e)
    (hd : Squarefree d) (hs : 0 < s) (h : u^2 ∣ e*(d*s^2)) :
    (u:ℝ) ≤ e*(s:ℝ) := by
  exact_mod_cast Nat.le_of_dvd (mul_pos he hs) (content_divides hu he hd hs h)

/-- Distinct reduction of two directions forces the full prime power
into the content of their common scalar multiple. -/
theorem content_of_distinct {R : Type*} [CommRing R] {r v : R × R} {e c : R}
    (h1 : e*v.1 = c*r.1) (h2 : e*v.2 = c*r.2)
    (h : IsUnit (v.1*r.2 - v.2*r.1)) : e = 0 := by
  have he : e*(v.1*r.2 - v.2*r.1) = 0 := by
    linear_combination r.2*h1 - r.1*h2
  exact h.mul_right_cancel (he.trans (zero_mul _).symm)

theorem exceptional_content {m m₀ mi t e : ℕ} (he : 0 < e)
    (hm : m = m₀ * mi * t) (h : t^2 ∣ e) {lam : ℝ} (hl : (e:ℝ) ≤ lam) :
    (m:ℝ)^2 ≤ lam * ((m₀:ℝ) * mi)^2 := by
  have ht : (t:ℝ)^2 ≤ lam :=
    (show (t:ℝ)^2 ≤ (e:ℝ) by exact_mod_cast Nat.le_of_dvd he h).trans hl
  rw [hm, Nat.cast_mul, Nat.cast_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

end BeyondBox.TwistDirections
