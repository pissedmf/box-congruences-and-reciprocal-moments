module

public import BeyondBox.TwistEuler.Good
public import BeyondBox.TwistEuler.Bad

/-!
# The local series at arbitrary positive exponents
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ} {p : ℕ}

variable (r R S) (e : Bool) (ν : ℝ)

def G (p : ℕ) (s : Fin (n+1) → ℝ) :=
  if p.Prime then
    if p ∈ S then badMass r R S e ν p else 1 + theta r R S e p * beta r p s
  else 1

def damping (S : Finset ℕ) (ν : ℝ) (s : Fin (n+1) → ℝ) (p : ℕ) (u : State n) : ℝ :=
  if p ∈ S then ((p:ℝ)^u.h)^ν else exp (-s u.i * log ((p:ℝ)^u.h))

def localTerm (s : Fin (n+1) → ℝ) (p : ℕ) (u : State n) :=
  if u = 0 then 1 else
    if Valid S p u then coefficient r R S e p u * damping S ν s p u else 0

variable {r R S}

theorem localTerm_zero (s : Fin (n+1) → ℝ) (p : ℕ) :
    localTerm r R S e ν s p 0 = 1 := by simp [localTerm]

theorem continuous_G (r : ℕ → Fin (n+1) → ℕ) (R : ℕ → ℕ → ℕ) (S : Finset ℕ) (p : ℕ) :
    Continuous (G r R S e ν p) := by
  unfold G
  by_cases hp : p.Prime
  · by_cases hs : p ∈ S
    · simp only [hp,hs,ite_true]; exact continuous_const
    simp only [hp,hs,ite_true,ite_false]
    exact continuous_const.add (continuous_const.mul (continuous_beta r hp))
  simp only [hp,ite_false]
  exact continuous_const

variable (h : Bounds r R S)
include h in
theorem Bounds.G_pos (p : ℕ) (s : Fin (n+1) → ℝ) : 0 < G r R S e ν p s := by
  unfold G
  by_cases hp : p.Prime
  · rw [ite_eq_left hp]
    by_cases hs : p ∈ S
    · rw [ite_eq_left hs]; exact h.badMass_pos e ν hp
    rw [ite_eq_right hs]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (h.theta_bound e hp hs).1
      (h.beta_bounds hp hs s).1)
  simp [hp]

include h in
theorem Bounds.localTerm_nonneg (s : Fin (n+1) → ℝ) (p : ℕ) (u : State n) :
    0 ≤ localTerm r R S e ν s p u := by
  unfold localTerm
  split
  · exact zero_le_one
  split
  · rename_i hu
    refine mul_nonneg (h.coefficient_nonneg e hu.1 u) ?_
    unfold damping
    split <;> positivity
  exact le_rfl

theorem localTerm_good (hp : p.Prime) (hs : p ∉ S)
    (s : Fin (n+1) → ℝ) (ht : ∀ i, 0 < s i) (i : Fin (n+1)) (k : ℕ) :
    localTerm r R S e ν s p (.on i k) =
    theta r R S e p * (r p i:ℝ) * (x p (s i))^(k+1) := by
  have hn : State.on i k ≠ 0 := by intro eq; cases eq
  have hv : Valid S p (State.on i k) := ⟨hp,fun h => False.elim (hs h)⟩
  rw [localTerm,ite_eq_right hn,ite_eq_left hv,coefficient_good e hs,damping,ite_eq_right hs,
    State.i_on,State.h_on,log_pow,x,max_eq_left (ht i).le,mul_pow,← exp_natCast_mul,
    show -s i * ((↑(k+1:ℕ):ℝ) * log p) = (↑(k+1:ℕ):ℝ) * (-s i * log p) by ring]
  ring

theorem localTerm_bad (hp : p.Prime) (hs : p ∈ S)
    (s : Fin (n+1) → ℝ) (i : Fin (n+1)) (k : ℕ) :
    localTerm r R S e ν s p (.on i k) =
      if i = 0 then badTerm r R S e ν p k else 0 := by
  have hn : State.on i k ≠ 0 := by intro eq; cases eq
  rw [localTerm,ite_eq_right hn]
  by_cases hi : i = 0
  · subst i; simp [Valid, hp, badTerm,damping,hs]
  simp [Valid,hp,hi,hs]

end BeyondBox.TwistEuler
