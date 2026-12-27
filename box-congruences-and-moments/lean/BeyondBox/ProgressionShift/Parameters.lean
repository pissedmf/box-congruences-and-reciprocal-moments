module

public import BeyondBox.ProgressionShift.Base

/-!
# Choice of exponents and integer shift length
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

theorem parameters (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (θ η ω : ℝ) (k : ℕ), θ ≤ δ ∧ θ ≤ 1/4 ∧ 0 < η ∧ 0 < ω ∧ 0 < k ∧
      ω ≤ η ∧ 1/2 ≤ η * k ∧ ω + η * r ≤ 1/4 + θ ∧
      η + ω * (↑(2*k) : ℝ) + η * r * 2 ≤ 2*θ := by
  let θ := min δ (1/4)
  have ht : 0 < θ := lt_min hδ (by norm_num)
  let η := θ / (2 * (r:ℝ) + 2)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((1/2) / η)
  have hk' : 0 < k := by exact_mod_cast lt_trans (show (0 : ℝ) < (1/2) / η by positivity) hk
  let ω := η / (↑(2*k) : ℝ)
  have hw : 0 < ω := by unfold ω; positivity
  have hw' : ω ≤ η :=
    div_le_self he.le (by exact_mod_cast (show 1 ≤ 2*k by omega))
  have hx : η * (2 * (r:ℝ) + 2) = θ := div_mul_cancel₀ _ (by positivity)
  have hy : ω * (↑(2*k) : ℝ) = η := div_mul_cancel₀ _ (by positivity)
  refine ⟨θ,η,ω,k,min_le_left _ _,min_le_right _ _,he,hw,hk',hw',?_,?_,?_⟩
  · rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hk).le
  · linarith
  · linarith

theorem length_choice {P η ω : ℝ} {k r : ℕ}
    (hp : 1 ≤ P) (hη : 0 < η) (hw : ω ≤ η) (he : 1/2 ≤ η*k) :
    ∃ U : ℕ, k ≤ U ∧ P^ω ≤ U ∧ P^(1/2 : ℝ) ≤ (U : ℝ)^k ∧
      (∀ N B : ℝ, N ≤ B * (U:ℝ)^r → 0 ≤ B → N ≤ B * ((k:ℝ) + 2)^r * P^(η * r)) := by
  let U := k + ⌈P^η⌉₊
  have hl : P^η ≤ U := (Nat.le_ceil _).trans
    (by exact_mod_cast (Nat.le_add_left ⌈P^η⌉₊ k))
  have hp' : 0 < P := by linarith
  have hu : (U : ℝ) ≤ ((k:ℝ) + 2) * P^η := by
    have hx := Nat.ceil_lt_add_one (show 0 ≤ P^η by positivity)
    have hz := Real.one_le_rpow hp hη.le
    unfold U
    rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)]
  refine ⟨U,Nat.le_add_right _ _,(Real.rpow_le_rpow_of_exponent_le hp hw).trans hl,?_,?_⟩
  · refine (Real.rpow_le_rpow_of_exponent_le hp he).trans ?_
    rw [Real.rpow_mul_natCast hp'.le]
    exact pow_le_pow_left₀ (by positivity) hl _
  · intro N B hN hB
    rw [Real.rpow_mul_natCast hp'.le,mul_assoc,← mul_pow]
    exact hN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) hB)

end BeyondBox.ProgressionShift
