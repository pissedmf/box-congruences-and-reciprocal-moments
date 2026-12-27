module

public import BeyondBox.PellGaps.Approx
public import BeyondBox.PellGaps.Circle

/-!
# Uniform upper and lower estimates at every scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

namespace Quad
variable (Q : Quad)

theorem simple_pair {P : Orbit} (hd : P.d = Q.D) {N k : ℕ} (hk : 0 < k)
    (h : ((Q.A : ℝ) + 1) * P.E ^ k ≤ N) :
    gap Q.α N ≤ (P.E ^ (2*k))⁻¹ := by
  have hax : P.X k ≤ Q.A * P.X k :=
    le_mul_of_one_le_left (P.X_pos _).le Q.pos
  have hxy := P.Y_lt_X k
  have hh : Q.A * P.X k + P.Y k ≤ N := by
    have hxy' : (P.Y k : ℝ) < P.X k := by exact_mod_cast hxy
    have hA := Q.A_pos
    have hb := mul_le_mul_of_nonneg_left (P.X_le_power k)
      (show 0 ≤ (Q.A : ℝ) + 1 by positivity)
    have hb' : (Q.A : ℝ) * P.X k + P.Y k ≤ N := by linarith
    exact_mod_cast hb'
  obtain ⟨hm,he⟩ := pair_factor (P.Y_pos hk) (hxy.trans_le hax) hh
  obtain ⟨p,hp⟩ := Q.double_error hd k
  have hl := gap_le_error Q.α hm p
  rw [he, ← mul_assoc, hp] at hl
  exact hl

theorem upper_uniform {P : Orbit} (hd : P.d = Q.D) (N : ℕ) :
    scaled Q.α N ≤ (((Q.A : ℝ) + 1) * P.E)^2 := by
  have ha : 0 < (Q.A : ℝ) + 1 := add_pos Q.A_pos one_pos
  have he := P.E_pos
  by_cases hc : ((Q.A : ℝ) + 1) * P.E ≤ N
  · have heN : P.E ≤ N / ((Q.A : ℝ) + 1) := (le_div_iff₀' ha).mpr hc
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (P.one_lt_E.le.trans heN) P.one_lt_E
    have hp : 0 < k := by
      by_contra! hn
      simp only [show k = 0 by omega, zero_add, pow_one] at hk'
      exact (not_lt.mpr heN) hk'
    have hv := Q.simple_pair hd hp ((le_div_iff₀' ha).mp hk)
    have hN : (N : ℝ) ≤ ((Q.A : ℝ) + 1) * P.E * P.E ^ k := by
      rw [pow_succ, div_lt_iff₀ ha] at hk'
      linarith
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg (N : ℝ))).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos he _), mul_comm 2 k, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg N) hN _
  · have hv := (gap_bounds Q.α N).2
    exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith : gap Q.α N ≤ 1)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg N) (le_of_not_ge hc) _)

/-- The order estimate with its full quantifier over all integers at least two. -/
theorem all_scales :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → c ≤ scaled Q.α N ∧ scaled Q.α N ≤ C := by
  obtain ⟨P,hd⟩ := Q.exists_orbit
  exact ⟨_, _, div_pos Q.m_pos (add_pos Q.S_pos Q.A_pos),
    pow_pos (mul_pos (add_pos Q.A_pos one_pos) P.E_pos) 2,
    fun N h ↦ ⟨Q.lower_uniform h, Q.upper_uniform hd N⟩⟩

end Quad
end BeyondBox.PellGaps
