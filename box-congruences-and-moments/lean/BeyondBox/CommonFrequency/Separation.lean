module

public import BeyondBox.CommonFrequency.SignedDomain

/-!
# Fourier expansion of the real separation threshold
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {M j l : ℕ} {D : ℝ}

/-- The signed difference, translated to positive representatives, fits
strictly inside this auxiliary period. -/
abbrev period (M : ℕ) := 4*M+2

def cutoff (M : ℕ) (D : ℝ) : ℕ := min M ⌊D⌋₊

theorem near_iff (hD : 0 ≤ D) (hj : j ≤ M) (hl : l ≤ M) :
    |(j : ℝ)-l| ≤ D ↔
    M - cutoff M D < M+1+j-l ∧ M+1+j-l ≤ M+1+cutoff M D := by
  have h (u v : ℕ) : (u : ℝ)-v ≤ D ↔ u ≤ v+⌊D⌋₊ := by
    rcases le_total v u with h|h
    · rw [← Nat.cast_sub h,← Nat.le_floor_iff hD]
      omega
    exact iff_of_true ((sub_nonpos.mpr (Nat.cast_le.mpr h)).trans hD)
      (h.trans (Nat.le_add_right _ _))
  have hn : -D ≤ (j:ℝ)-l ↔ (l:ℝ)-j ≤ D := by constructor <;> intro <;> linarith
  rw [abs_le,hn,h,h,cutoff]
  omega

def diffCoeff (M : ℕ) (D : ℝ) (k : ZMod (period M)) : ℂ :=
  (if k = 0 then 1 else 0) -
    transfer (↑(M - cutoff M D)) (2 * cutoff M D + 1) k * char (-k * (↑(M+1 : ℕ) : ZMod (period M)))

theorem transfer_diff {q n : ℕ} [NeZero q] (hn : n ≤ q) (k y z : ZMod q) :
    ‖(if k = 0 then 1 else 0 : ℂ) - transfer y n k * char (-k*z)‖ ≤ 2 * tariff k := by
  have h : ‖(if k = 0 then 1 else 0 : ℂ)‖ ≤ tariff k := by
    split
    · subst k; simp [tariff]
    · rw [norm_zero]; exact tariff_nonneg _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,unit,mul_one,two_mul]
  exact add_le_add h (transfer_le hn y k)

theorem diffCoeff_le (D : ℝ) (k : ZMod (period M)) :
    ‖diffCoeff M D k‖ ≤ 2 * tariff k := by
  unfold diffCoeff
  exact transfer_diff (by unfold cutoff period; omega) k _ _

theorem apart_fourier (hD : 0 ≤ D) (hj : j ≤ M) (hl : l ≤ M) :
    apart D j l =
      ∑ k : ZMod (period M), diffCoeff M D k *
        (char (-k * (j : ZMod (period M))) * conj (char (-k * (l : ZMod (period M))))) := by
  let d := cutoff M D
  have hd : d ≤ M := min_le_left _ _
  have hE : 2*d+1 = (M+1+d)-(M-d) := by omega
  have hU : M+1+d < period M := by unfold period; omega
  have hx : M+1+j-l < period M := by unfold period; omega
  have he : apart D j l =
      1 - hits (↑(M+1+j-l) : ZMod (period M)) (2*d+1) ↑(M-d) := by
    rw [hE,hits_interval (by omega) hU hx,apart]
    simp only [d,← near_iff hD hj hl]
    split_ifs <;> norm_num <;> linarith
  let A (k : ZMod (period M)) := char (-k * (j : ZMod (period M))) *
    conj (char (-k * (l : ZMod (period M))))
  have ha : (∑ k : ZMod (period M), (if k = 0 then (1:ℂ) else 0) * A k) = 1 := by
    simp [ite_mul,A]
  rw [he,completed_hits]
  simp only [diffCoeff,sub_mul,sum_sub_distrib]
  congr 1
  · exact ha.symm
  · refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc,conj_char,← addition,← addition]
    congr 2
    rw [Nat.cast_sub (by omega : l ≤ M+1+j),Nat.cast_add (M+1) j]
    ring

end BeyondBox.CommonFrequency
