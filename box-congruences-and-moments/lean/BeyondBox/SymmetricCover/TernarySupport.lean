module

public import BeyondBox.SymmetricCover.TernaryIntegral
public import BeyondBox.SymmetricCover.SlopeLevels

/-!
# Disjointness and support at the ternary place
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

variable {z : ℤ_[3] × ℤ_[3]} {h k : ℕ}

theorem ternary_off (he : ¬contact 3 z k) (l : ℕ) :
    slopeContribution 3 (shell 3 0 k) l z = 0 :=
  slope_off (Set.Subset.refl _) he l

theorem ternary_on (hz : contact 3 z k) (l : ℕ) :
    slopeContribution 3 (shell 3 0 k) l z =
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 7 : ℝ) * ↑l)) := by
  unfold slopeContribution contribution
  exact indicator_of_mem (show z ∈ onSlope ((3 : ℕ) : ℤ_[3]) (shell 3 0 k) from hz) _

theorem mixed_off (r : ℤ_[3]) (he : ¬contact 3 z (3 * h)) : mixedCell h r z = 0 := by
  have h₁ (l : ℕ) : slopeContribution 3 (residueAt (3 * h) r \ specialAt h r) l z = 0 :=
    slope_off (Set.Subset.trans sdiff_subset cell_shell) he l
  have h₂ (l : ℕ) : slopeContribution 3 (specialAt h r) l z = 0 :=
    slope_off cell_shell he l
  rw [mixedCell, h₁, h₂, add_zero]

theorem broad_off (he : ¬contact 3 z k) : broadCell k z = 0 := by
  rw [broadCell]
  split
  next hd =>
    have hm : ¬contact 3 z (3 * (k / 3)) := by rwa [show 3 * (k / 3) = k by omega]
    rw [mixed_off _ hm, mixed_off _ hm, add_zero]
  next => exact slope_off (Set.Subset.refl _) he _

theorem middle_off (he : ¬contact 3 z 3) : middleCell z = 0 := by
  have hd (n : ℕ) : deepCell (n + 1) z = 0 := slope_off cell_shell he _
  rw [middleCell, mixed_off (h := 1) _ he]
  simp [hd]

theorem table_no_contact (he : ∀ k, 0 < k → ¬contact 3 z k) :
    ternaryTable z = baseCell z := by
  have hb (n : ℕ) : broadCell (n + 4) z = 0 := broad_off (he _ (by omega))
  rw [ternaryTable, ternary_off (he 1 (by decide)),
    ternary_off (he 2 (by decide)), middle_off (he 3 (by decide))]
  simp [hb]

theorem base_vanishes (hz : contact 3 z k) (hk : 0 < k) : baseCell z = 0 := by
  obtain ⟨u, v⟩ := z
  have hv : ¬(3 : ℤ_[3]) ∣ v := hz.1
  have ha : Level 3 (u ^ 2 - v ^ 2) k := (slope_shell (p := 3) hv).mp hz
  have hu : ¬(3 : ℤ_[3]) ∣ u := by
    intro e
    have hd := (dvd_sub_right (dvd_trans e (dvd_pow_self u (by decide)))).mp (ha.dvd hk)
    exact hv (ternary_prime.dvd_of_dvd_pow hd)
  simp [baseCell, contribution, indicator, ball, unitSet, hu, hv]

theorem table_contact (hz : contact 3 z k) (hk : 0 < k) :
    ternaryTable z =
      if k = 1 then ENNReal.ofReal 1
      else if k = 2 then ENNReal.ofReal ((3 : ℝ) ^ ((1 / 7 : ℝ) * 6))
      else if k = 3 then middleCell z
      else broadCell k z := by
  have hn {j : ℕ} (h : k ≠ j) : ¬contact 3 z j := fun e => h (hz.unique e)
  rw [ternaryTable, base_vanishes hz hk, zero_add]
  by_cases he : k = 1
  · subst k
    have hb (n : ℕ) : broadCell (n + 4) z = 0 := broad_off (hn (by omega))
    rw [ternary_off (hn (by decide : 1 ≠ 2)), middle_off (hn (by decide)),
      ternary_on hz]
    simp [hb]
  rw [ternary_off (hn he), zero_add, ite_eq_right he]
  by_cases he' : k = 2
  · subst k
    have hb (n : ℕ) : broadCell (n + 4) z = 0 := broad_off (hn (by omega))
    rw [middle_off (hn (by decide)), ternary_on hz]
    simp [hb]
  rw [ternary_off (hn he'), zero_add, ite_eq_right he']
  by_cases h₃ : k = 3
  · have hb (n : ℕ) : broadCell (n + 4) z = 0 := broad_off (hn (by omega))
    simp [hb, h₃]
  rw [middle_off (hn h₃), zero_add, ite_eq_right h₃, tsum_eq_single (k - 4)]
  · rw [Nat.sub_add_cancel (by omega : 4 ≤ k)]
  · intro n hne
    exact broad_off (hn (by omega))

end BeyondBox.SymmetricCover
