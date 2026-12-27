module

public import BeyondBox.PellGaps.Circle

/-!
# Excluding competing denominators at the exact norm threshold
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

namespace Quad
variable (Q : Quad)

theorem norm_up {p q : ℤ} {e : ℝ} (h : p ≠ 0 ∨ q ≠ 0) (he : |Q.α * q - p| ≤ e) :
    (Q.m : ℝ) ≤ e * Q.S * |(q : ℝ)| + Q.A * e ^ 2 := by
  have he' := (abs_nonneg _).trans he
  have ha := Q.A_pos
  have hs := Q.S_pos
  refine (Q.norm_min h (Or.inl rfl)).trans ?_
  calc
    _ ≤ e * (Q.S * |(q : ℝ)| + Q.A * e) := by
      gcongr
    _ = _ := by ring

/-- A quantitative form of the final exclusion argument. -/
theorem unique_approx {p q r t : ℤ} {e : ℝ}
    (hq : 0 < q) (ht : 0 < t) (htq : (t : ℝ) ≤ 5 / 4 * q)
    (hp : |Q.α * q - p| ≤ e) (hr : |Q.α * t - r| ≤ e)
    (hprod : e * q ≤ (Q.m : ℝ) / Q.S) (he : 16 * Q.A * e ^ 2 ≤ Q.m) :
    r = p ∧ t = q := by
  have hq' := Int.cast_pos (R := ℝ) |>.mpr hq
  have ht' := Int.cast_pos (R := ℝ) |>.mpr ht
  have he' := (abs_nonneg _).trans hp
  have hs := Q.S_pos
  have h₁ := Q.norm_up (Or.inr hq.ne') hp
  have h₂ := Q.norm_up (Or.inr ht.ne') hr
  rw [abs_of_pos hq'] at h₁
  rw [abs_of_pos ht'] at h₂
  rw [le_div_iff₀ hs] at hprod
  have h₃ := mul_le_mul_of_nonneg_left htq (mul_nonneg he' hs.le)
  have hdist : e * Q.S * |(t : ℝ) - q| ≤ 5 / 16 * (Q.m : ℝ) := by
    rcases le_total (q : ℝ) t with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [Q.m_pos]
  by_contra! hn
  have hne : r - p ≠ 0 ∨ t - q ≠ 0 := by omega
  have hb : |Q.α * (↑(t-q : ℤ) : ℝ) - (↑(r-p : ℤ) : ℝ)| ≤ 2 * e := by
    push_cast
    rw [show Q.α * (t - (q : ℝ)) - (r - (p : ℝ)) =
        (Q.α * t - r) - (Q.α * q - p) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hc := Q.norm_up hne hb
  rw [Int.cast_sub] at hc
  linarith [Q.m_pos]

theorem gap_lower_at_approx {p q : ℤ} {N : ℕ} (hN : 2 ≤ N) (hq : 0 < q)
    (hcap : (N : ℝ) ^ 2 ≤ 5 / 4 * q)
    (hprod : |Q.α * q - p| * q ≤ (Q.m : ℝ) / Q.S)
    (he : 16 * Q.A * |Q.α * q - p| ^ 2 ≤ Q.m) :
    |Q.α * q - p| ≤ gap Q.α N := by
  obtain ⟨w,hw,hw'⟩ := gap_attained Q.α hN
  obtain ⟨ht,hb⟩ := denom_bounds hw
  have hcap' : (denom w : ℝ) ≤ 5 / 4 * q :=
    le_trans (by exact_mod_cast hb : (denom w : ℝ) ≤ (N : ℝ) ^ 2) hcap
  rw [← hw', near]
  by_contra! hh
  obtain ⟨hr,hq'⟩ := Q.unique_approx hq ht hcap' le_rfl hh.le hprod he
  rw [hr, hq'] at hh
  exact (lt_irrefl _ hh)

end Quad
end BeyondBox.PellGaps
