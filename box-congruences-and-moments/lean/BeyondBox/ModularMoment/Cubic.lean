module

public import BeyondBox.ModularMoment.Uniform
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Twisting by a new equation and cubic interpolation
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {α : Type*} [Fintype α] {t p : ℕ} [NeZero p]

def twist (a : α → ZMod p) (w : α → ℂ) (d : ℕ) (c : ZMod p) (x : α) :=
  w x * ZMod.stdAddChar (a x ^ d * c)

theorem twist_mass (a : α → ZMod p) (w : α → ℂ) (d : ℕ) (c : ZMod p) :
    mass univ (twist a w d c) = mass univ w := by
  simp [twist,mass,AddChar.norm_apply]

/-- The new frequency can be held fixed and included in the weights. -/
theorem twist_average (k : Fin (t+1) → ℕ) (a : α → ZMod p) (w : α → ℂ) (s : ℕ) :
    moment k a w s =
      (∑ c, moment (fun i : Fin t => k i.castSucc) a (twist a w (k (Fin.last t)) c) s) / p := by
  let e := Fin.snocEquiv (fun _ : Fin (t+1) => ZMod p)
  have he (v : ZMod p × (Fin t → ZMod p)) :
      polyWave k a w (e v) =
        polyWave (fun i : Fin t => k i.castSucc) a (twist a w (k (Fin.last t)) v.1) v.2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [Fin.sum_univ_castSucc]
    simp only [e, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc,
      AddChar.map_add_eq_mul,twist]
    ring
  unfold moment
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, ← sum_div, ← div_mul_eq_div_div, pow_succ]
  simp only [he]

theorem twist_bound (k : Fin (t+1) → ℕ) (a : α → ZMod p) (w : α → ℂ)
    (s : ℕ) {L : ℝ}
    (h : ∀ v : α → ℂ, moment (fun i : Fin t => k i.castSucc) a v s ≤ L * mass univ v ^ s) :
    moment k a w s ≤ L * mass univ w ^ s := by
  rw [twist_average, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p) : (0:ℝ) < p)]
  refine (sum_le_sum fun c _ => h (twist a w (k (Fin.last t)) c)).trans_eq ?_
  simp [twist_mass,ZMod.card,mul_comm]

/-- Two adjacent Cauchy inequalities give the exact Hölder exponent. -/
theorem tenth (k : Fin t → ℕ) (a : α → ZMod p) (w : α → ℂ) :
    moment k a w 5 ^ 3 ≤ moment k a w 3 * moment k a w 6 ^ 2 := by
  have h3 := moment_nonneg k a w 3
  have h5 := moment_nonneg k a w 5
  rcases h5.eq_or_lt with he|hp
  · rw [← he,zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg h3 (sq_nonneg _)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (moment k a w 5 ^ 2)^2 := by ring
    _ ≤ (moment k a w 4 * moment k a w 6)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (convex k a w 4) 2
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (convex k a w 3) (sq_nonneg _)).trans_eq (by ring)

def cubic (i : Fin 3) := i.val + 1
def quadratic (i : Fin 2) := cubic i.castSucc

theorem degree_three : (∑ i, cubic i) = 6 := by
  simp [Fin.sum_univ_succ,cubic]

theorem degree_two : (∑ i, quadratic i) = 3 := by
  simp [Fin.sum_univ_succ,quadratic,cubic]

theorem losses {N : ℕ} (hn : 0 < N) {C : ℝ} (hc : 1 ≤ C)
    (h : (N:ℝ)^2 ≤ C*p) :
    loss quadratic N p ≤ C^2 ∧ loss cubic N p ≤ C^3 * N := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hn' : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hn
  have h₁ : max 1 ((N:ℝ)/p) ≤ C := max_le hc
    ((div_le_iff₀ hp).mpr ((le_self_pow₀ hn' (by decide : 2 ≠ 0)).trans h))
  have h₂ : max 1 ((N:ℝ)^2/p) ≤ C := max_le hc ((div_le_iff₀ hp).mpr h)
  have h₃ : max 1 ((N:ℝ)^3/p) ≤ C * N := max_le
    (one_le_mul_of_one_le_of_one_le hc hn') ((div_le_iff₀ hp).mpr (by
      rw [pow_succ, mul_right_comm C]
      exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))
  have hl : loss quadratic N p ≤ C^2 := by
    simp [loss,quadratic,cubic,Fin.prod_univ_succ]
    exact (mul_le_mul h₁ h₂ (by positivity) (zero_le_one.trans hc)).trans_eq (sq _).symm
  refine ⟨hl,?_⟩
  unfold loss
  rw [Fin.prod_univ_castSucc]
  refine (mul_le_mul hl h₃ (by positivity) (sq_nonneg _)).trans_eq ?_
  ring

end BeyondBox.ModularMoment
