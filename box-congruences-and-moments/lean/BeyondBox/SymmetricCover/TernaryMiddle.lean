module

public import BeyondBox.SymmetricCover.TernarySupport

/-!
# The exact ternary losses along a normalized branch
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

variable {r c v t : ℤ_[3]} {h l k : ℕ}

theorem ternary_residues (hc : ¬(3 : ℤ_[3]) ∣ c) :
    (3 : ℤ_[3]) ∣ c - 1 ∨ (3 : ℤ_[3]) ∣ c - -1 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide
  rcases h (PadicInt.toZModPow 1 c) with hx | hx | hx
  · have he := (padic_ball_fibre 0 c 1).mpr (by rw [map_zero]; exact hx)
    exact (hc (by simpa [ball] using he)).elim
  · left
    have he := (padic_ball_fibre 1 c 1).mpr (by rw [map_one]; exact hx)
    simpa [ball] using he
  · right
    have he := (padic_ball_fibre (-1) c 1).mpr (by rw [map_neg, map_one]; exact hx)
    simpa [ball] using he

theorem ternary_choice (hc : ¬(3 : ℤ_[3]) ∣ c) :
    ∃ r : ℤ_[3], (r = 1 ∨ r = -1) ∧ r ^ 2 = 1 ∧
      (3 : ℤ_[3]) ∣ c - r ∧ ¬(3 : ℤ_[3]) ∣ c - -r := by
  have hs (h₁ : (3 : ℤ_[3]) ∣ c - 1) (h₂ : (3 : ℤ_[3]) ∣ c - -1) : False := by
    apply prime_three_not_two ternary_prime
    rw [show (2 : ℤ_[3]) = c - -1 - (c - 1) by ring]
    exact dvd_sub h₂ h₁
  rcases ternary_residues hc with h | h
  · exact ⟨1, Or.inl rfl, one_pow _, h, hs h⟩
  · exact ⟨-1, Or.inr rfl, by norm_num, h, by rw [neg_neg]; exact fun e => hs e h⟩

def ternaryPower (l : ℕ) := ENNReal.ofReal ((3 : ℝ) ^ ((1 / 7 : ℝ) * (l : ℝ)))

theorem mixed_value (hv : ¬(3 : ℤ_[3]) ∣ v) (hc : ¬(3 : ℤ_[3]) ∣ c)
    (he : t ^ 2 - 1 = 3 ^ (3 * h) * c) (hr : r ^ 2 = 1) (hh : 0 < h) :
    mixedCell h r (t * v, v) =
      if (3 : ℤ_[3]) ∣ c - r then
        ternaryPower (if (3 : ℤ_[3]) ^ 2 ∣ r - (1 + 3 ^ h * r) * c
          then 4 * (3 * h) + 6 else 4 * (3 * h) + 2)
      else 0 := by
  have hi : t ∈ residueAt (3 * h) r ↔ (3 : ℤ_[3]) ∣ c - r := by
    rw [residueAt, cell_criterion ternary_prime hc he]
    simp
  have hx : t ∈ specialAt h r ↔ (3 : ℤ_[3]) ^ 2 ∣ r - (1 + 3 ^ h * r) * c :=
    cell_criterion ternary_prime hc he _
  have hu (ht : (3 : ℤ_[3]) ^ 2 ∣ r - (1 + 3 ^ h * r) * c) : (3 : ℤ_[3]) ∣ c - r :=
    hi.mp (exceptional_subset ternary_prime hr hh (hx.mpr ht))
  simp only [mixedCell, slopeContribution, contribution, indicator, Nat.cast_ofNat, slope_mem hv,
    mem_sdiff, hi, hx, ternaryPower]
  by_cases e : (3 : ℤ_[3]) ^ 2 ∣ r - (1 + 3 ^ h * r) * c
  · simp [e, hu e]
  · by_cases f : (3 : ℤ_[3]) ∣ c - r <;> simp [e, f]

theorem deep_value (hv : ¬(3 : ℤ_[3]) ∣ v) (hc : ¬(3 : ℤ_[3]) ∣ c)
    (he : t ^ 2 - 1 = 3 ^ 3 * c) (l : ℕ) :
    deepCell l (t * v, v) =
      if Level 3 (4 * c - 1) l then ternaryPower (deepLoss l) else 0 := by
  simp only [deepCell, slopeContribution, contribution, indicator, Nat.cast_ofNat, slope_mem hv,
    contactAt, cell_criterion ternary_prime hc he, ternaryPower]

variable (L : CubicTheory (3 : ℤ_[3]))

theorem three_weight {j : ℕ} (hv : ¬(3 : ℤ_[3]) ∣ v)
    (hc : ¬(3 : ℤ_[3]) ∣ c) (he : t ^ 2 - 1 = 3 ^ k * c)
    (hd : Level 3 (residual 3 c k) j) :
    modelWeight (q := 3) L oddQuad (t * v, v) =
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 7 : ℝ) * (oddLoss L c k j : ℝ))) :=
  odd_chart (p := 3) L hv hc he hd

theorem middle_model (hv : ¬(3 : ℤ_[3]) ∣ v) (hc : ¬(3 : ℤ_[3]) ∣ c)
    (he : t ^ 2 - 1 = 3 ^ 3 * c) (hd : 4 * c - 1 ≠ 0) :
    modelWeight (q := 3) L oddQuad (t * v, v) = middleCell (t * v, v) := by
  have hl := padic_level hd
  let n := (4 * c - 1).valuation
  have hn : Level 3 (4 * c - 1) n := hl
  have h₁ : (3 : ℤ_[3]) ∣ c - 1 ↔ 3 ∣ 4 * c - 1 := by
    rw [show 4 * c - 1 = c - 1 + 3 * c by ring, dvd_add_left (dvd_mul_right _ _)]
  rw [middleCell, mixed_value (h := 1) hv hc he (by norm_num) (by decide)]
  by_cases hz : n = 0
  · have hu : ¬(3 : ℤ_[3]) ∣ c - 1 := by
      rw [h₁]
      exact level_zero.mp (hz ▸ hn)
    have hr := (ternary_residues hc).resolve_left hu
    have hzero (i : ℕ) : deepCell (i + 1) (t * v, v) = 0 := by
      rw [deep_value hv hc he, ite_eq_right]
      intro hi
      have := hi.unique ternary_prime hn
      omega
    have hj : Level 3 (residual 3 c (3 * 1)) 3 :=
      middle_contact (l := 0) (hz ▸ hn)
    rw [three_weight L hv hc he hj, table_ordinary (h := 1) (r := -1) L ternary_prime hc
      (by decide) hj (by norm_num) (dvd_sub_comm.mp hr), ite_eq_left hr]
    simp only [hzero, tsum_zero, add_zero, ternaryPower]
  · have hu := h₁.mpr (hn.dvd (Nat.pos_of_ne_zero hz))
    have hr : ¬(3 : ℤ_[3]) ∣ c - -1 := by
      intro e
      apply prime_three_not_two ternary_prime
      rw [show (2 : ℤ_[3]) = c - -1 - (c - 1) by ring]
      exact dvd_sub e hu
    have hj := middle_contact hn
    rw [ite_eq_right hr, zero_add, tsum_eq_single (n - 1)]
    · rw [deep_value hv hc he, Nat.sub_add_cancel (by omega : 1 ≤ n), ite_eq_left hn,
        three_weight L hv hc he hj, table_deep L ternary_prime hc hn
        (Nat.pos_of_ne_zero hz)]
      rfl
    · intro i hi
      rw [deep_value hv hc he, ite_eq_right]
      intro h
      have := h.unique ternary_prime hn
      omega

end BeyondBox.SymmetricCover
