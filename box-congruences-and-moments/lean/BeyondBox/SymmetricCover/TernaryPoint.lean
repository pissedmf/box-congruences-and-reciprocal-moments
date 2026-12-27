module

public import BeyondBox.SymmetricCover.TernaryMiddle

/-!
# The ternary integral of the conductor weight
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

variable (L : CubicTheory (3 : ℤ_[3])) {v t c : ℤ_[3]} {k : ℕ}

theorem broad_model (hv : ¬(3 : ℤ_[3]) ∣ v) (hc : ¬(3 : ℤ_[3]) ∣ c)
    (he : t ^ 2 - 1 = 3 ^ k * c) (hk : 4 ≤ k) :
    modelWeight (q := 3) L oddQuad (t * v, v) = broadCell k (t * v, v) := by
  have hj := upper_contact (c := c) ternary_prime (show 3 < k by omega)
  rw [three_weight L hv hc he hj, broadCell]
  split
  next hd =>
    obtain ⟨h, rfl⟩ : ∃ h, k = 3 * h := ⟨k / 3, by omega⟩
    have hh : 0 < h := by omega
    obtain ⟨r, hr, hr₂, h₁, h₂⟩ := ternary_choice hc
    rw [show 3 * h / 3 = h by omega,
      table_ordinary L ternary_prime hc hh hj (by rw [pow_succ, hr₂, one_mul] : r ^ 3 = r)
        (dvd_sub_comm.mp h₁)]
    have hp := mixed_value hv hc he hr₂ hh
    have hm := mixed_value hv hc he (show (-r) ^ 2 = 1 by rw [neg_sq, hr₂]) hh
    rw [ite_eq_left h₁] at hp
    rw [ite_eq_right h₂] at hm
    rcases hr with rfl | rfl
    · rw [hp, hm, add_zero]
      rfl
    · rw [neg_neg] at hm
      rw [hp, hm, zero_add]
      rfl
  next hd =>
    have hm := table_noncube L ternary_prime hc hd
    rw [min_eq_right (by omega : 3 ≤ k), ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 2)] at hm
    rw [hm, ternary_on (contact.intro (p := 3) hv hc he)]

theorem positive_model (hv : ¬(3 : ℤ_[3]) ∣ v) (hc : ¬(3 : ℤ_[3]) ∣ c)
    (he : t ^ 2 - 1 = 3 ^ k * c) (hk : 0 < k)
    (hd : resolvent ((t * v) ^ 2 - v ^ 2) v ≠ 0) :
    modelWeight (q := 3) L oddQuad (t * v, v) = ternaryTable (t * v, v) := by
  rw [table_contact (contact.intro (p := 3) hv hc he) hk]
  split
  next h =>
    subst k
    rw [three_weight L hv hc he (lower_contact hc (by decide)),
      show oddLoss L c 1 1 = 0 from table_noncube L ternary_prime hc (k := 1) (by decide)]
    norm_num
  next h₁ =>
    split
    next h =>
      subst k
      rw [three_weight L hv hc he (lower_contact hc (by decide)),
        show oddLoss L c 2 2 = 6 from table_noncube L ternary_prime hc (k := 2) (by decide)]
      norm_num
    next h₂ =>
      split
      next h =>
        subst k
        apply middle_model L hv hc he
        intro e
        apply hd
        have ha : (t * v) ^ 2 - v ^ 2 = 3 ^ 3 * c * v ^ 2 := by rw [← he]; ring
        rw [normalize_resolvent ha, show residual 3 c 3 = 3 ^ 3 * (4 * c - 1) by
          unfold residual; ring, e, mul_zero, mul_zero]
      next h₃ => exact broad_model L hv hc he (by omega)

theorem ternary_square {z : ℤ_[3]} (h : ¬(3 : ℤ_[3]) ∣ z) : (3 : ℤ_[3]) ∣ z ^ 2 - 1 := by
  rw [show z ^ 2 - 1 = (z - 1) * (z - -1) by ring]
  exact (ternary_residues h).elim (fun e => dvd_mul_of_dvd_left e _) (fun e => dvd_mul_of_dvd_right e _)

theorem ternary_model_away {u : ℤ_[3]} (ha : ¬(3 : ℤ_[3]) ∣ u ^ 2 - v ^ 2)
    (hprim : ¬(3 : ℤ_[3]) ∣ u ∨ ¬(3 : ℤ_[3]) ∣ v) :
    modelWeight (q := 3) L oddQuad (u, v) = ternaryTable (u, v) := by
  obtain ⟨hd, h₃⟩ := unit_at_three L ternary_prime ha v
  have hq : oddQuad (resolvent (u ^ 2 - v ^ 2) v) = 0 := by
    rw [oddQuad, (Level.valuation (q := 3) (level_zero.mpr hd))]
  have hn (k : ℕ) (hk : 0 < k) (hz : contact 3 (u,v) k) : False :=
    ha (((slope_shell hz.1).mp hz).dvd hk)
  rw [modelWeight_level (q := 3) L oddQuad hprim (level_zero.mpr ha) (level_zero.mpr hd) hq.le,
    h₃, hq, table_no_contact hn]
  have hap : (3 : ℤ_[3]) ∣ u ∨ (3 : ℤ_[3]) ∣ v := by
    by_contra! h
    apply ha
    rw [show u ^ 2 - v ^ 2 = (u ^ 2 - 1) - (v ^ 2 - 1) by ring]
    exact dvd_sub (ternary_square h.1) (ternary_square h.2)
  rcases hap with hu | hv
  · have hv := hprim.resolve_left (not_not.mpr hu)
    simp [baseCell, loss, contribution, indicator, ball, unitSet, hu, hv]
  · have hu := hprim.resolve_right (not_not.mpr hv)
    simp [baseCell, loss, contribution, indicator, ball, unitSet, hu, hv]

theorem ternary_model {u : ℤ_[3]} (ha : u ^ 2 - v ^ 2 ≠ 0)
    (hd : resolvent (u ^ 2 - v ^ 2) v ≠ 0) :
    modelWeight (q := 3) L oddQuad (u, v) = ternaryTable (u, v) := by
  by_cases hprim : ¬(3 : ℤ_[3]) ∣ u ∨ ¬(3 : ℤ_[3]) ∣ v
  · by_cases hu : (3 : ℤ_[3]) ∣ u ^ 2 - v ^ 2
    · have hv : ¬(3 : ℤ_[3]) ∣ v := by
        intro e
        have h := (dvd_sub_left (dvd_trans e (dvd_pow_self _ (by decide)))).mp hu
        exact hprim.elim (fun h' => h' (ternary_prime.dvd_of_dvd_pow h)) (fun h' => h' e)
      obtain ⟨t, he⟩ := ((ternary_local v hv).dvd : v ∣ u)
      rw [mul_comm] at he
      subst u
      have hr : t ^ 2 - 1 ≠ 0 := by
        intro e
        apply ha
        rw [show (t * v) ^ 2 - v ^ 2 = (t ^ 2 - 1) * v ^ 2 by ring, e, zero_mul]
      have hk := padic_level hr
      have ht : (3 : ℤ_[3]) ∣ t ^ 2 - 1 := by
        rw [show (t * v) ^ 2 - v ^ 2 = (t ^ 2 - 1) * v ^ 2 by ring] at hu
        exact (ternary_prime.dvd_or_dvd hu).resolve_right
          (fun e => hv (ternary_prime.dvd_of_dvd_pow e))
      have hn := hk.pos ht
      obtain ⟨c, hc, hc'⟩ := hk
      exact positive_model L hv hc hc' hn hd
    · exact ternary_model_away L hu hprim
  · push Not at hprim
    have hn (k : ℕ) (_ : 0 < k) (hz : contact 3 (u,v) k) : False := hz.1 hprim.2
    rw [table_no_contact hn]
    simp [modelWeight, baseCell, contribution, indicator, ball, unitSet, hprim.1, hprim.2]

end BeyondBox.SymmetricCover
