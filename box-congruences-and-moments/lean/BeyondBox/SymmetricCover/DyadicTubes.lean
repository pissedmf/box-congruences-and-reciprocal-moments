module

public import BeyondBox.SymmetricCover.Tubes

/-!
# Exact depth and the exceptional two-adic splitting
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] [IsDomain R] {p t x y : R} {n : ℕ}

theorem level_iff (hp : Prime p) :
    Level p x n ↔ p ^ n ∣ x ∧ ¬p ^ (n + 1) ∣ x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨dvd_mul_right _ _, ?_⟩
    rintro ⟨v, hv⟩
    rw [pow_succ, mul_assoc] at hv
    exact hu ⟨v, mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hv⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    refine ⟨u, ?_, rfl⟩
    rintro ⟨v, rfl⟩
    exact hu ⟨v, by rw [pow_succ, mul_assoc]⟩

private theorem one_factor (hp : Prime p) (hx : Level p x 1)
    (he : p ^ (n + 1) ∣ x * y) : p ^ n ∣ y := by
  obtain ⟨u, hu, h⟩ := hx
  obtain ⟨v, hv⟩ := he
  rw [h, pow_one, mul_assoc, pow_succ', mul_assoc] at hv
  apply (prime_pow_cancel hp hu).mp
  rw [mul_comm]
  exact ⟨v, mul_left_cancel₀ hp.ne_zero hv⟩

theorem dyadic_decomposition (hp : Prime (2 : R)) (hn : 2 ≤ n) :
    circle (2 : R) 0 (n + 1) = ball 2 1 n ∪ ball 2 (-1) n ∧
    Disjoint (ball (2 : R) 1 n) (ball 2 (-1) n) := by
  have sep (t : R) (h₁ : (2 : R) ^ 2 ∣ t - 1) (h₂ : (2 : R) ^ 2 ∣ t - -1) : False := by
    have h : (2 : R) ^ 2 ∣ 2 := by
      have e := dvd_sub h₂ h₁
      rwa [show (t - -1) - (t - 1) = 2 by ring] at e
    exact ((level_one hp).mp ⟨1, hp.not_dvd_one, by simp⟩).2 h
  have hdiff (t : R) : (2 : R) ∣ t - 1 ↔ (2 : R) ∣ t - -1 :=
    dvd_iff_dvd_of_dvd_sub ⟨-1, by ring⟩
  constructor
  · ext t
    change (2 : R) ^ (n + 1) ∣ t ^ 2 - 1 - 0 ↔
      (2 : R) ^ n ∣ t - 1 ∨ (2 : R) ^ n ∣ t - -1
    rw [show t ^ 2 - 1 - 0 = (t - 1) * (t - -1) by ring]
    constructor
    · intro h
      have h₁ : (2 : R) ∣ t - 1 :=
        (hp.dvd_or_dvd (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) h)).elim id
          (hdiff t).mpr
      have h₂ := (hdiff t).mp h₁
      by_cases e : (2 : R) ^ 2 ∣ t - 1
      · rw [mul_comm] at h
        exact Or.inl (one_factor hp ((level_one hp).mpr ⟨h₂, sep t e⟩) h)
      · exact Or.inr (one_factor hp ((level_one hp).mpr ⟨h₁, e⟩) h)
    · rw [pow_succ]
      rintro (h | h)
      · exact mul_dvd_mul h ((hdiff t).mp (dvd_trans (dvd_pow_self _ (by omega)) h))
      · rw [mul_comm (t - 1)]
        exact mul_dvd_mul h ((hdiff t).mpr (dvd_trans (dvd_pow_self _ (by omega)) h))
  · exact Set.disjoint_left.mpr fun {t} h₁ h₂ => sep t
      (dvd_trans (pow_dvd_pow _ hn) h₁) (dvd_trans (pow_dvd_pow _ hn) h₂)

end BeyondBox.SymmetricCover
