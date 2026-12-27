module

public import BeyondBox.SymmetricCover.Three
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

/-!
# Deep quadratic contact at three and the one exceptional lift
-/

@[expose] public section

noncomputable section

open BeyondBox.SymmetricCover.Binary
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {c r b d : R} {l h : ℕ}

theorem prime_three_not_two (hp : Prime (3 : R)) : ¬(3 : R) ∣ 2 := by
  intro ht
  exact hp.not_dvd_one (by rw [show (1 : R) = 3 - 2 by ring]; exact dvd_sub (dvd_refl _) ht)

theorem tail_simple (hp : Prime (3 : R)) (hd : (3 : R) ∣ d) :
    ∃ x : R, (3 : R) ∣ (Binary.mk 1 1 b d).eval x 1 ∧
      ¬(3 : R) ∣ (Binary.mk 1 1 b d).slope x := by
  by_cases hb : (3 : R) ∣ b
  · refine ⟨-1, ?_, ?_⟩
    · rw [show (Binary.mk 1 1 b d).eval (-1) 1 = d - b by simp only [eval]; ring]
      exact dvd_sub hd hb
    · rw [show (Binary.mk 1 1 b d).slope (-1) = 1 + b by simp only [Binary.slope]; ring,
        dvd_add_left hb]
      exact hp.not_dvd_one
  · exact ⟨0, by simpa [eval] using hd, by simpa [Binary.slope] using hb⟩

variable [IsDomain R]

theorem wild_deep (L : CubicTheory (3 : R)) (hp : Prime (3 : R)) (hc : ¬(3 : R) ∣ c)
    (hl : Level 3 (4 * c - 1) (3 + l)) :
    L.exponent (normalized 3 c 3) = l % 2 := by
  have hfd := translateOne_level hp hc hl
  have e : (3 : R) ∣ 1 - c := by
    rw [show 1 - c = 3 * c - (4 * c - 1) by ring]
    exact dvd_sub (dvd_mul_right _ _) (hl.dvd (by omega))
  obtain ⟨b, hb⟩ := e
  obtain ⟨u, -, eu⟩ := hl.neg
  let f : Binary R := ⟨1, 1, b, 3 ^ l * u⟩
  have ht : translateOne c = ⟨1, 3, 3 ^ 2 * b, 3 ^ 3 * (3 ^ l * u)⟩ := by
    unfold translateOne
    rw [hb, eu, pow_add, mul_assoc]
    congr 1
    ring
  have hs : L.exponent (translateOne c) = L.exponent f := by
    apply L.affine _ _ 3 0 (3 ^ 3) hp.ne_zero (pow_ne_zero _ hp.ne_zero)
    intro x y
    rw [ht]
    simp only [f, eval]
    ring
  have hdisc : (translateOne c).disc = 3 ^ 6 * f.disc := by
    rw [ht]
    simp only [f, disc]
    ring
  rw [hdisc, show 3 + (3 + l) = 6 + l by omega] at hfd
  have hv := Level.cancel_power hp hfd
  rw [show (3 : ℕ) = 3 * 1 by decide, scale_cube L hp, shift_exponent L _ 1,
    ← translateOne_eq, hs]
  by_cases h0 : l = 0
  · subst l
    exact L.small hv (by decide)
  obtain ⟨x, hfx, hfx'⟩ := tail_simple (b := b) hp
    (dvd_mul_of_dvd_left (dvd_pow_self _ h0) u)
  exact L.simple (prime_three_not_two hp) f x l hv hfx hfx'

/-- In either residue class r, precisely one of the three lifts gives the
exceptional index. This computes the lift without any distribution assumption. -/
theorem exceptional_lift (hp : Prime (3 : R)) (hr : r ^ 2 = 1) (hh : 0 < h)
    (i : Fin 3) :
    (3 : R) ^ 2 ∣ r - (1 + 3 ^ h * r) * (r + 3 * (i.val : R)) ↔
      i = if h = 1 then 2 else 0 := by
  have aux (x : R) : (3 : R) ^ 2 ∣ 3 * x ↔ 3 ∣ x := by
    rw [sq]
    constructor
    · rintro ⟨v, hv⟩
      rw [mul_assoc] at hv
      exact ⟨v, mul_left_cancel₀ hp.ne_zero hv⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, by ring⟩
  by_cases e : h = 1
  · subst h
    have he : r - (1 + 3 ^ 1 * r) * (r + 3 * (i.val : R)) =
        -(3 * ((i.val : R) + 1)) - 3 ^ 2 * (r * i.val) := by
      linear_combination (-3) * hr
    rw [he, dvd_sub_left (dvd_mul_right _ _), dvd_neg, aux, ite_eq_left rfl]
    fin_cases i <;> norm_num [hp.not_dvd_one, prime_three_not_two hp]
  · have he : r - (1 + 3 ^ h * r) * (r + 3 * (i.val : R)) =
        -(3 * (i.val : R)) - 3 ^ h * (r * (r + 3 * i.val)) := by ring
    rw [he, dvd_sub_left (dvd_mul_of_dvd_left (pow_dvd_pow (3 : R)
      (by omega : 2 ≤ h)) _), dvd_neg, aux, ite_eq_right e]
    fin_cases i <;> norm_num [hp.not_dvd_one, prime_three_not_two hp]

end BeyondBox.SymmetricCover
