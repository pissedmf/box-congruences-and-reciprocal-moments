module

public import BeyondBox.PowerProbability.Growth

/-!
# Winning for a positive single-prime liminf or limsup
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

theorem prime_upper {S : Set ℕ} {p : ℕ} (hp : Nat.Prime p) (hpS : p ∈ S)
    {Q : ℝ} (hQ : 1 ≤ Q) (x γ : ℝ) : U S Q x γ ≤ p := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  obtain ⟨i, h₁, h₂⟩ := exists_nat_pow_near hQ hp'
  have hpi := pow_pos hp.pos i
  have hs : Supported S (p^i) := by
    intro t ht
    obtain ⟨ht, hd, _⟩ := Nat.mem_primeFactors.mp ht
    have he := ((Nat.dvd_prime hp).mp (ht.dvd_of_dvd_pow hd)).resolve_left ht.ne_one
    exact he.symm ▸ hpS
  refine (U_le hpi (by simpa only [Nat.cast_pow] using h₁)).trans ?_
  rw [weight_eq_inv hpi hs, ← div_eq_mul_inv, Nat.cast_pow]
  rw [pow_succ'] at h₂
  have hpi' : 0 < (p : ℝ)^i := pow_pos (zero_lt_one.trans hp') _
  refine (mul_le_of_le_one_right (by positivity)
    ((AddCircle.norm_le_half_period _ one_ne_zero).trans (by norm_num))).trans ?_
  exact ((div_lt_iff₀ hpi').mpr h₂).le

theorem single_liminf {Q : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (ht : Tendsto Q atTop atTop) (hs : ∀ᶠ n in atTop, Q n ^ (1+ε) ≤ Q (n+1))
    {p : ℕ} (hp : Nat.Prime p) :
    AbsoluteWinning {x | 0 < liminf (fun j => U {p} (Q j) x 0) atTop} := by
  refine winning_mono ?_ (winning_power hε ht hs hp.pos)
  rintro x ⟨δ, hδ, h⟩
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun j => U {p} (Q j) x 0) :=
    ⟨p, (ht.eventually (eventually_ge_atTop 1)).mono
      fun j hj => prime_upper hp (Set.mem_singleton _) hj x 0⟩
  exact hδ.trans_le (le_liminf_of_le hb.isCoboundedUnder_ge h)

/-- One height sequence suffices to obtain a positive limsup over real heights. -/
theorem single_limsup {p : ℕ} (hp : Nat.Prime p) :
    AbsoluteWinning {x | 0 < limsup (fun Q => U {p} Q x 0) atTop} := by
  let Q := fun j : ℕ => (2 : ℝ)^((2 : ℕ)^j)
  have ht : Tendsto Q atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
  have hs : ∀ᶠ n in atTop, Q n ^ (1 + (1 : ℝ)) ≤ Q (n+1) := by
    refine Eventually.of_forall fun n => ?_
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    unfold Q
    rw [pow_succ 2 n, pow_mul]
  refine winning_mono ?_ (winning_power zero_lt_one ht hs hp.pos)
  rintro x ⟨δ, hδ, h⟩
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun Q => U {p} Q x 0) :=
    ⟨p, (eventually_ge_atTop 1).mono
      fun Q hQ => prime_upper hp (Set.mem_singleton _) hQ x 0⟩
  refine hδ.trans_le (le_limsup_of_le hb ?_)
  intro b h'
  obtain ⟨j, hj, hj'⟩ := (h.and (ht.eventually h')).exists
  exact hj.trans hj'

end BeyondBox.PowerProbability
