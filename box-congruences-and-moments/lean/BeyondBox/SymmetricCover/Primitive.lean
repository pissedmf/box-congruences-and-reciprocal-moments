module

public import BeyondBox.SymmetricCover.Two
public import BeyondBox.SymmetricCover.DyadicTubes

/-!
# From primitive pairs to the local exponents
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p a c u v : R} {k j : ℕ}

theorem unramified (L : CubicTheory p) (hp : Prime p) (ha : ¬p ∣ a)
    (hd : ¬p ∣ resolvent a v) :
    L.exponent (specialized a v) = 0 := by
  apply L.small _ (by decide)
  rw [local_discriminant, level_zero]
  exact fun e => (hp.dvd_or_dvd e).elim (fun h => ha (hp.dvd_of_dvd_pow h)) hd

theorem unit_at_three (L : CubicTheory (3 : R)) (hp : Prime (3 : R)) (ha : ¬(3 : R) ∣ a)
    (v : R) :
    ¬(3 : R) ∣ resolvent a v ∧ L.exponent (specialized a v) = 0 := by
  have hd : ¬(3 : R) ∣ resolvent a v := by
    rw [resolvent, show 4 * a - 27 * v ^ 2 = a + 3 * (a - 9 * v ^ 2) by ring,
      dvd_add_left (dvd_mul_right _ _)]
    exact ha
  exact ⟨hd, unramified L hp ha hd⟩

/-- Localizing at A, the second coordinate becomes a unit. -/
theorem branch_coordinate (hp : Prime p) (hu : ∀ z : R, ¬p ∣ z → IsUnit z)
    (hprim : ¬p ∣ u ∨ ¬p ∣ v) (ha : Level p (u ^ 2 - v ^ 2) k) (hk : 0 < k) :
    ¬p ∣ v ∧ ∃ c : R, ¬p ∣ c ∧ u ^ 2 - v ^ 2 = p ^ k * c * v ^ 2 := by
  have hv : ¬p ∣ v := by
    intro he
    have h := (dvd_sub_left (dvd_trans he (dvd_pow_self v (by decide : (2 : ℕ) ≠ 0)))).mp
      (ha.dvd hk)
    exact hprim.elim (fun e => e (hp.dvd_of_dvd_pow h)) (fun e => e he)
  obtain ⟨d, hd, e⟩ := ha
  obtain ⟨c, hc⟩ := (((hu v hv).pow 2).dvd : v ^ 2 ∣ d)
  refine ⟨hv, c, ?_, ?_⟩
  · exact fun h => hd (hc.symm ▸ (dvd_mul_of_dvd_right h (v ^ 2)))
  · rw [e, hc]
    ring

variable [IsDomain R]

theorem all_tame (L : CubicTheory p) (hp : Prime p) (hu : ∀ z : R, ¬p ∣ z → IsUnit z)
    (hp2 : ¬p ∣ (2 : R)) (hp3 : ¬p ∣ (3 : R))
    (hprim : ¬p ∣ u ∨ ¬p ∣ v) (ha : Level p (u ^ 2 - v ^ 2) k)
    (hd : Level p (resolvent (u ^ 2 - v ^ 2) v) j) :
    2 * L.exponent (specialized (u ^ 2 - v ^ 2) v) + j % 2 =
      (if k % 3 = 0 then 0 else 4) + 3 * (j % 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [unit_exponent L hp hp2 hp3 (level_zero.mp ha) hd, ite_eq_left (by decide : 0 % 3 = 0)]
    omega
  have hj : j = 0 := by
    by_contra he
    exact separated hp hp3 hprim (ha.dvd hk) (hd.dvd (Nat.pos_of_ne_zero he))
  obtain ⟨hv, c, hc, he⟩ := branch_coordinate hp hu hprim ha hk
  have hv₀ : v ≠ 0 := fun e => hv (by rw [e]; exact dvd_zero _)
  rw [normalize_branch L hv₀ he, tame_exponent L hp hp3 hc hk, hj]
  split <;> decide

theorem dyadic_total (L : DyadicTheory R) (hp : Prime (2 : R))
    (hu : ∀ z : R, ¬(2 : R) ∣ z → IsUnit z) (H : oddResidual R)
    (hv : ¬(2 : R) ∣ v) (ha : Level 2 (u ^ 2 - v ^ 2) k) :
    let a := u ^ 2 - v ^ 2
    ¬(2 : R) ∣ resolvent a v ∧
    2 * L.exponent (specialized a v) + L.quad (resolvent a v) =
      if k % 3 = 0 then 0 else 4 := by
  have h4 := odd_resolvent (u := u) H hv
  have hd := dyadic_unit hp h4
  dsimp only
  refine ⟨hd, ?_⟩
  rw [L.odd _ h4]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [unramified L.toCubicTheory hp (level_zero.mp ha) hd]
    decide
  obtain ⟨-, c, hc, he⟩ := branch_coordinate hp hu (Or.inr hv) ha hk
  have hv₀ : v ≠ 0 := fun e => hv (by rw [e]; exact dvd_zero _)
  have h3 : ¬(2 : R) ∣ 3 := by
    intro e
    exact hp.not_dvd_one (by rw [show (1 : R) = 3 - 2 by ring]; exact dvd_sub e (dvd_refl _))
  rw [normalize_branch L.toCubicTheory hv₀ he, tame_exponent L.toCubicTheory hp h3 hc hk]
  split <;> decide

theorem dyadic_depth (hp : Prime (2 : R)) (H : oddResidual R) (hu : ¬(2 : R) ∣ u)
    (hv : ¬(2 : R) ∣ v) (ha : Level 2 (u ^ 2 - v ^ 2) k) : 3 ≤ k := by
  have hd : (2 : R) ^ 3 ∣ u ^ 2 - v ^ 2 := by
    rw [show (2 : R) ^ 3 = 8 by ring, show u ^ 2 - v ^ 2 = u ^ 2 - 1 - (v ^ 2 - 1) by ring]
    exact dvd_sub (odd_square H hu) (odd_square H hv)
  by_contra! he
  exact ((level_iff hp).mp ha).2 (dvd_trans (pow_dvd_pow _ (by omega)) hd)

end BeyondBox.SymmetricCover
