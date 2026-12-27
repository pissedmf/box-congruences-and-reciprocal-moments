module

public import BeyondBox.TwistEuler.Weights

/-!
# Summability at exceptional primes after a power tilt
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ} {p : ℕ}

variable (r R S) (e : Bool) (ν : ℝ)

def badTerm (p k : ℕ) := coefficient r R S e p (.on 0 k) * ((p:ℝ)^(k+1))^ν

def badMass (p : ℕ) := 1 + ∑' k, badTerm r R S e ν p k

variable {r R S}

namespace Bounds

variable (h : Bounds r R S)
include h

theorem coefficient_nonneg (hp : p.Prime) (x : State n) :
    0 ≤ coefficient r R S e p x := by
  have hz := h.z0_pos p
  have hb : 0 ≤ localB r R S p x := by unfold localB; split <;> positivity
  cases e
  · exact hb
  change 0 ≤ localA r R S p x
  by_cases hx : x = 0
  · simp [localA,hx]
  rw [localA,ite_eq_right hx]
  refine div_nonneg ?_ hz.le
  by_cases hs : p ∈ S
  · exact (h.bad_exact hp hs x hx).1
  rw [localExact,ite_eq_right hs, ← inv_pow]
  have h1 := inv_le_half hp
  have hn : 0 ≤ (p:ℝ)⁻¹ := by positivity
  exact mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) hb

theorem weights_nonneg (q : P n S) : 0 ≤ weights r R S e q := by
  rw [weights_eq]
  exact mul_nonneg (h.initial_positive e).le (prod_nonneg
    (fun p hp => h.coefficient_nonneg e (q.property p hp).1 _))

theorem badTerm_nonneg (hp : p.Prime) (k : ℕ) : 0 ≤ badTerm r R S e ν p k :=
  mul_nonneg (h.coefficient_nonneg e hp _) (by positivity)

theorem badMass_pos (hp : p.Prime) : 0 < badMass r R S e ν p :=
  add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (h.badTerm_nonneg e ν hp))

theorem badTerm_summable (hp : p.Prime) (hs : p ∈ S) (hν : ν < 1) :
    Summable (badTerm r R S e ν p) := by
  obtain ⟨D,hD⟩ := h.bounded p hp hs
  let C := if e then (D:ℝ)/z0 r R S p else (D:ℝ)
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have hz := h.z0_pos p
  have hbound (k : ℕ) : coefficient r R S e p (.on 0 k) ≤ C/(p:ℝ)^(k+1) := by
    have hDk : (R p (k+1):ℝ) ≤ D := by exact_mod_cast hD (k+1) k.succ_pos
    have hn : State.on (0:Fin (n+1)) k ≠ 0 := by intro hx; cases hx
    unfold coefficient C
    split
    · rw [localA, ite_eq_right hn, div_right_comm (D:ℝ)]
      apply div_le_div_of_nonneg_right _ hz.le
      exact (h.bad_exact hp hs _ hn).2.trans (div_le_div_of_nonneg_right hDk (by positivity))
    · rw [localB,ite_eq_right hn,ite_eq_left hs,State.h_on]
      exact div_le_div_of_nonneg_right hDk (by positivity)
  have hc : (p:ℝ)^(ν-1) < 1 := rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hg := ((hasSum_geometric_of_lt_one (by positivity) hc).summable.mul_left C).comp_injective
    Nat.succ_injective
  refine Summable.of_nonneg_of_le (h.badTerm_nonneg e ν hp) ?_ hg
  intro k
  refine (mul_le_mul_of_nonneg_right (hbound k) (show 0 ≤ ((p:ℝ)^(k+1))^ν by positivity)).trans_eq ?_
  change _ = C * ((p:ℝ)^(ν-1))^(k+1)
  rw [rpow_sub_one hp0.ne',div_pow,← rpow_mul_natCast hp0.le,mul_comm ν,
    rpow_natCast_mul hp0.le]
  ring

end Bounds

end BeyondBox.TwistEuler
