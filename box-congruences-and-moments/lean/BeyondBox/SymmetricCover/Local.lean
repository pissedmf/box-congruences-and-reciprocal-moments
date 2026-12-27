module

public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Local cubic orders and primitive inputs
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p x y : R} {n m : ℕ}

/-- Exact order with respect to the prime element p. -/
def Level (p x : R) (n : ℕ) := ∃ u : R, ¬p ∣ u ∧ x = p ^ n * u

theorem level_zero : Level p x 0 ↔ ¬p ∣ x := by
  simp [Level]

theorem Level.dvd (h : Level p x n) (hn : 0 < n) : p ∣ x := by
  obtain ⟨u, -, rfl⟩ := h
  exact dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') _

theorem Level.pos (h : Level p x n) (hx : p ∣ x) : 0 < n := by
  by_contra! e
  have he : n = 0 := Nat.eq_zero_of_le_zero e
  rw [he, level_zero] at h
  exact h hx

theorem level_one [IsDomain R] (hp : Prime p) :
    Level p x 1 ↔ p ∣ x ∧ ¬p ^ 2 ∣ x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [pow_one, sq]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rintro ⟨v, hv⟩
    exact hu ⟨v, mul_left_cancel₀ hp.ne_zero (hv.trans (mul_assoc p p v))⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    refine ⟨u, ?_, by rw [pow_one]⟩
    rintro ⟨v, rfl⟩
    exact hu ⟨v, by ring⟩

theorem Level.add_power (h : Level p x n) (m : ℕ) :
    Level p (p ^ m * x) (m + n) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, hu, by rw [pow_add, mul_assoc]⟩

theorem Level.mul_unit (h : Level p x n) (hp : Prime p) (hy : ¬p ∣ y) :
    Level p (y * x) n := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨y * u, fun e => (hp.dvd_or_dvd e).elim hy hu, by ring⟩

theorem Level.cancel_power [IsDomain R] (hp : Prime p) (h : Level p (p ^ m * x) (m + n)) :
    Level p x n := by
  obtain ⟨u, hu, e⟩ := h
  rw [pow_add, mul_assoc] at e
  exact ⟨u, hu, mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) e⟩

theorem Level.neg (h : Level p x n) : Level p (-x) n := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨-u, by simpa using hu, by ring⟩

/-- Integral binary cubic written in descending powers of the first variable. -/
structure Binary (R : Type*) where
  a : R
  b : R
  c : R
  d : R

namespace Binary

def eval (f : Binary R) (x y : R) : R :=
  f.a * x ^ 3 + f.b * x ^ 2 * y + f.c * x * y ^ 2 + f.d * y ^ 3

def slope (f : Binary R) (x : R) : R := 3 * f.a * x ^ 2 + 2 * f.b * x + f.c

def disc (f : Binary R) : R :=
  f.b ^ 2 * f.c ^ 2 - 4 * f.a * f.c ^ 3 - 4 * f.b ^ 3 * f.d -
    27 * f.a ^ 2 * f.d ^ 2 + 18 * f.a * f.b * f.c * f.d

def noSquare (p : R) (f : Binary R) : Prop :=
  ∀ x y : R, (¬p ∣ x ∨ ¬p ∣ y) → ¬p ^ 2 ∣ f.eval x y

theorem noSquare_eisenstein [IsDomain R] (hp : Prime p) {f : Binary R} (ha : ¬p ∣ f.a)
    (hb : p ∣ f.b) (hc : p ∣ f.c) (hd : Level p f.d 1) : noSquare p f := by
  rintro x y hxy h
  have hax : p ∣ f.a * x ^ 3 := by
    have h₁ := dvd_trans (show p ∣ p ^ 2 by exact dvd_pow_self p (by decide)) h
    rw [eval] at h₁
    have h₂ : p ∣ f.d * y ^ 3 := dvd_mul_of_dvd_left (hd.dvd (by decide)) _
    have h₃ : p ∣ f.c * x * y ^ 2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _
    have h₄ : p ∣ f.b * x ^ 2 * y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _
    exact (dvd_add_left h₄).mp ((dvd_add_left h₃).mp ((dvd_add_left h₂).mp h₁))
  have hx : p ∣ x := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hax).resolve_left ha)
  have hy : ¬p ∣ y := hxy.resolve_left (not_not.mpr hx)
  have hl : p ^ 2 ∣ f.a * x ^ 3 + f.b * x ^ 2 * y + f.c * x * y ^ 2 := by
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, hs⟩ := hc
    refine ⟨f.a * p * r ^ 3 + f.b * r ^ 2 * y + s * r * y ^ 2, ?_⟩
    rw [hs]
    ring
  have hr := (dvd_add_right hl).mp h
  obtain ⟨u, hu, hdu⟩ := hd
  obtain ⟨v, hv⟩ := hr
  rw [hdu, pow_one, sq p, mul_assoc, mul_assoc] at hv
  have hq : p ∣ u * y ^ 3 := ⟨v, mul_left_cancel₀ hp.ne_zero hv⟩
  exact hy (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hq).resolve_left hu))

theorem noSquare_reverse [IsDomain R] (hp : Prime p) {f : Binary R} (ha : Level p f.a 1)
    (hb : p ∣ f.b) (hc : p ∣ f.c) (hd : ¬p ∣ f.d) : noSquare p f := by
  let g : Binary R := ⟨f.d, f.c, f.b, f.a⟩
  have h : noSquare p g := noSquare_eisenstein hp hd hc hb ha
  intro x y hxy
  rw [show f.eval x y = g.eval y x by unfold g eval; dsimp only; ring]
  exact h y x hxy.symm

end Binary

/-- Standard local inputs. The first is invariance of the generic algebra
under a rational change of variables. The next two are the index formula and
the maximality criterion for primitive binary cubics. The last follows by
splitting off a simple root and taking the quadratic resolvent at odd p. -/
structure CubicTheory (p : R) where
  exponent : Binary R → ℕ
  affine : ∀ f g : Binary R, ∀ e r l : R, e ≠ 0 → l ≠ 0 →
    (∀ x y, f.eval (e * x + r * y) y = l * g.eval x y) → exponent f = exponent g
  index : ∀ (f : Binary R) (n : ℕ), Level p f.disc n → ∃ i : ℕ, exponent f + 2 * i = n
  maximal : ∀ (f : Binary R) (n : ℕ), Level p f.disc n → (¬p ∣ f.a ∨ ¬p ∣ f.d) →
    Binary.noSquare p f → exponent f = n
  simple : ¬p ∣ (2 : R) → ∀ (f : Binary R) (x : R) (n : ℕ), Level p f.disc n →
    p ∣ f.eval x 1 → ¬p ∣ f.slope x → exponent f = n % 2

theorem CubicTheory.small (L : CubicTheory p) {f : Binary R} (hd : Level p f.disc n)
    (hn : n ≤ 1) : L.exponent f = n := by
  obtain ⟨i, hi⟩ := L.index f n hd
  omega

end BeyondBox.SymmetricCover
