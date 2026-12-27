module

public import BeyondBox.SymmetricCover.ThreeTail
public import BeyondBox.SymmetricCover.Two

/-!
# The local loss table in the regular representation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p c r u v : R} {k j h l : ℕ}

/-- Local loss after applying the regular-character relation. -/
def loss (k j d₃ d₂ : ℕ) : ℕ := 4 * k + 3 * j - (2 * d₃ + d₂)

def oddLoss (L : CubicTheory p) (c : R) (k j : ℕ) : ℕ :=
  loss k j (L.exponent (normalized p c k)) (j % 2)

theorem lower_contact (hc : ¬(3 : R) ∣ c) (hk : k < 3) :
    Level 3 (residual 3 c k) k := by
  obtain ⟨n, he⟩ : ∃ n, 3 = k + (n + 1) := ⟨2 - k, by omega⟩
  refine ⟨4 * c - 3 ^ (n + 1), ?_, ?_⟩
  · rw [dvd_sub_left (dvd_pow_self _ (Nat.succ_ne_zero n)),
      show 4 * c = c + 3 * c by ring, dvd_add_left (dvd_mul_right _ _)]
    exact hc
  · unfold residual
    rw [show (27 : R) = 3 ^ (k + (n + 1)) by rw [← he]; ring, pow_add]
    ring

theorem upper_contact (hp : Prime (3 : R)) (hk : 3 < k) :
    Level 3 (residual 3 c k) 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 3 + (n + 1) := ⟨k - 4, by omega⟩
  refine ⟨4 * 3 ^ (n + 1) * c - 1, ?_, ?_⟩
  · rw [dvd_sub_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) _) _)]
    exact hp.not_dvd_one
  · unfold residual
    rw [pow_add]
    ring

theorem middle_contact (h : Level 3 (4 * c - 1) l) :
    Level 3 (residual 3 c 3) (3 + l) := by
  rw [show residual 3 c 3 = 3 ^ 3 * (4 * c - 1) by unfold residual; ring]
  exact h.add_power 3

variable [IsDomain R]

theorem tame_regular (L : CubicTheory p) (hp : Prime p) (hp3 : ¬p ∣ (3 : R))
    (hc : ¬p ∣ c) (hk : 0 < k) :
    oddLoss L c k 0 = 4 * k - (if k % 3 = 0 then 0 else 4) := by
  rw [oddLoss, loss, tame_exponent L hp hp3 hc hk]
  split <;> omega

theorem table_noncube (L : CubicTheory (3 : R)) (hp : Prime (3 : R))
    (hc : ¬(3 : R) ∣ c) (hk : k % 3 ≠ 0) :
    oddLoss L c k (min k 3) =
      if k = 1 then 0 else if k = 2 then 6 else 4 * k - 2 := by
  have h : Level 3 (residual 3 c k) (min k 3) := by
    rcases lt_or_ge k 3 with h | h
    · rw [min_eq_left h.le]
      exact lower_contact hc h
    · rw [min_eq_right h]
      exact upper_contact hp (by omega)
  rw [oddLoss, loss, noncube_exponent L hp hc h hk]
  split_ifs <;> omega

theorem table_ordinary (L : CubicTheory (3 : R)) (hp : Prime (3 : R))
    (hc : ¬(3 : R) ∣ c) (hh : 0 < h) (hd : Level 3 (residual 3 c (3 * h)) 3)
    (hr : r ^ 3 = r) (hrc : (3 : R) ∣ r - c) :
    oddLoss L c (3 * h) 3 =
      if (3 : R) ^ 2 ∣ r - (1 + 3 ^ h * r) * c then 4 * (3 * h) + 6 else 4 * (3 * h) + 2 := by
  rw [oddLoss, loss, wild_three L hp hc hh hd hr hrc]
  split <;> omega

theorem table_deep (L : CubicTheory (3 : R)) (hp : Prime (3 : R)) (hc : ¬(3 : R) ∣ c)
    (hl : Level 3 (4 * c - 1) l) (he : 0 < l) :
    oddLoss L c 3 (3 + l) =
      if l = 1 then 16 else if l = 2 then 20 else 12 + 6 * ((3 + l) / 2) := by
  rw [oddLoss, loss]
  rcases (show l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with rfl | rfl | h
  · rw [wild_four L hp hc hl]
    decide
  · rw [wild_five L hp hc hl]
    decide
  · obtain ⟨n, rfl⟩ : ∃ n, l = 3 + n := ⟨l - 3, by omega⟩
    rw [wild_deep L hp hc hl]
    split_ifs <;> omega

theorem table_even_second (L : DyadicTheory R) (hp : Prime (2 : R)) (H : oddResidual R)
    (hu : ¬(2 : R) ∣ u) :
    let a := u ^ 2 - (2 * v) ^ 2
    loss 0 (if (2 : R) ∣ v then 2 else 3) (L.exponent (specialized a (2 * v)))
      (L.quad (resolvent a (2 * v))) = if (2 : R) ∣ v then 6 else 0 := by
  obtain ⟨-, -, h₁, h₂⟩ := odd_first (w := v) L H hp hu
  dsimp only
  rw [loss, h₁, h₂]
  split <;> decide

theorem table_odd_second (L : DyadicTheory R) (hp : Prime (2 : R)) (H : oddResidual R)
    (hv : ¬(2 : R) ∣ v) (hc : ¬(2 : R) ∣ c) (ha : u ^ 2 - v ^ 2 = 2 ^ k * c * v ^ 2) :
    let a := u ^ 2 - v ^ 2
    loss k 0 (L.exponent (specialized a v)) (L.quad (resolvent a v)) =
      4 * k - (if k % 3 = 0 then 0 else 4) := by
  have h4 := odd_resolvent (u := u) H hv
  have hv₀ : v ≠ 0 := fun e => hv (by rw [e]; exact dvd_zero _)
  dsimp only
  rw [loss, L.odd _ h4, normalize_branch L.toCubicTheory hv₀ ha]
  by_cases he : k = 0
  · subst k
    simp
  have h3 : ¬(2 : R) ∣ 3 := by
    intro e
    exact hp.not_dvd_one (by rw [show (1 : R) = 3 - 2 by ring]; exact dvd_sub e (dvd_refl _))
  exact tame_regular L.toCubicTheory hp h3 hc (Nat.pos_of_ne_zero he)

end BeyondBox.SymmetricCover
