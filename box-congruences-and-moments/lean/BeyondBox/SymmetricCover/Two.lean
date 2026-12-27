module

public import BeyondBox.SymmetricCover.Contact

/-!
# Dyadic square classes and exponents
-/

@[expose] public section

noncomputable section

open BeyondBox.SymmetricCover.Binary
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {u v w a c q : R} {k : ℕ}

/-- The dyadic quadratic discriminant rule and the simple-root decomposition. -/
structure DyadicTheory (R : Type*) [CommRing R] extends CubicTheory (2 : R) where
  quad : R → ℕ
  scale : ∀ x y, x ≠ 0 → quad (x ^ 2 * y) = quad y
  odd : ∀ y, (4 : R) ∣ y - 1 → quad y = 0
  even : ∀ y, (8 : R) ∣ y - 2 → quad y = 3
  split : ∀ (f : Binary R) (x : R), (2 : R) ∣ f.eval x 1 → ¬(2 : R) ∣ f.slope x →
    f.disc ≠ 0 → exponent f = quad f.disc

def oddResidual (R : Type*) [CommRing R] : Prop :=
  ∀ z : R, (2 : R) ∣ z ∨ (2 : R) ∣ z - 1

theorem odd_square (H : oddResidual R) (hu : ¬(2 : R) ∣ u) :
    (8 : R) ∣ u ^ 2 - 1 := by
  obtain ⟨x, hx⟩ := (H u).resolve_left hu
  have he : u = 2 * x + 1 := by linear_combination hx
  rw [he]
  rcases H x with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r * (2 * r + 1), by rw [hr]; ring⟩
  · have e : x = 2 * r + 1 := by linear_combination hr
    exact ⟨(2 * r + 1) * (r + 1), by rw [e]; ring⟩

theorem dyadic_unit (hp : Prime (2 : R)) (h : (4 : R) ∣ q - 1) : ¬(2 : R) ∣ q := by
  have hq : (2 : R) ∣ q - 1 := dvd_trans (show (2 : R) ∣ 4 from ⟨2, by ring⟩) h
  exact fun e => hp.not_dvd_one ((dvd_iff_dvd_of_dvd_sub hq).mp e)

theorem dyadic_three (hp : Prime (2 : R)) (h : (8 : R) ∣ q - 2) : Level 2 q 1 := by
  obtain ⟨r, hr⟩ := h
  refine ⟨1 + 4 * r, dyadic_unit hp ⟨r, by ring⟩, ?_⟩
  linear_combination hr

theorem odd_resolvent (H : oddResidual R) (hv : ¬(2 : R) ∣ v) :
    (4 : R) ∣ resolvent (u ^ 2 - v ^ 2) v - 1 := by
  obtain ⟨r, hr⟩ := odd_square H hv
  rw [res_eq]
  exact ⟨u ^ 2 - 8 - 62 * r, by linear_combination -31 * hr⟩

variable [IsDomain R] (L : DyadicTheory R)

theorem even_resolvent (hp : Prime (2 : R)) (ha : ¬(2 : R) ∣ a)
    (hq : resolvent a v = 2 ^ 2 * q) (hn : q ≠ 0) :
    L.exponent (specialized a v) = L.quad q ∧ L.quad (resolvent a v) = L.quad q := by
  have h3 : ¬(2 : R) ∣ 3 := by
    intro e
    exact hp.not_dvd_one (by rw [show (1 : R) = 3 - 2 by ring]; exact dvd_sub e (dvd_refl _))
  have hd : (2 : R) ∣ resolvent a v := by
    rw [hq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have hA : a ≠ 0 := fun e => ha (by rw [e]; exact dvd_zero _)
  obtain ⟨h₁, h₂⟩ := simple_contact hp h3 ha hd
  have hd0 : (specialized a v).disc ≠ 0 := by
    rw [local_discriminant, hq]
    exact mul_ne_zero (pow_ne_zero _ hA) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hn)
  have he := L.split _ _ h₁ h₂ hd0
  rw [he, local_discriminant, hq, L.scale _ _ hA, L.scale _ _ hp.ne_zero]
  exact ⟨rfl, rfl⟩

theorem odd_first (H : oddResidual R) (hp : Prime (2 : R)) (hu : ¬(2 : R) ∣ u) :
    let v := 2 * w
    let a := u ^ 2 - v ^ 2
    let j := if (2 : R) ∣ w then 2 else 3
    let e := if (2 : R) ∣ w then 0 else 3
    ¬(2 : R) ∣ a ∧ Level 2 (resolvent a v) j ∧
      L.exponent (specialized a v) = e ∧ L.quad (resolvent a v) = e := by
  let a := u ^ 2 - (2 * w) ^ 2
  let q := u ^ 2 - 31 * w ^ 2
  have ha : ¬(2 : R) ∣ a := by
    rw [show a = u ^ 2 - (2 * w) ^ 2 from rfl, dvd_sub_left
      (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ (by decide)))]
    exact fun e => hu (hp.dvd_of_dvd_pow e)
  have hq : resolvent a (2 * w) = 2 ^ 2 * q := by
    unfold a q
    rw [res_eq]
    ring
  obtain ⟨r, hr⟩ := odd_square H hu
  refine ⟨ha, ?_⟩
  by_cases hw : (2 : R) ∣ w
  · have h4 : (4 : R) ∣ q - 1 := by
      obtain ⟨s, hs⟩ := hw
      exact ⟨2 * r - 31 * s ^ 2, by unfold q; rw [hs]; linear_combination hr⟩
    have h0 := dyadic_unit hp h4
    have he := even_resolvent L hp ha hq (fun e => h0 (by rw [e]; exact dvd_zero _))
    rw [L.odd _ h4] at he
    simp only [ite_eq_left hw]
    exact ⟨⟨q, h0, hq⟩, he⟩
  · have h8 : (8 : R) ∣ q - 2 := by
      obtain ⟨s, hs⟩ := odd_square H hw
      exact ⟨r - 31 * s - 4, by unfold q; linear_combination hr - 31 * hs⟩
    have h1 := dyadic_three hp h8
    have he := even_resolvent L hp ha hq (fun e => ((level_one hp).mp h1).2
      (by rw [e]; exact dvd_zero _))
    rw [L.even _ h8] at he
    simp only [ite_eq_right hw]
    exact ⟨hq.symm ▸ h1.add_power 2, he⟩

end BeyondBox.SymmetricCover
