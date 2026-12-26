module

public import BeyondBox.Examples.Spacing

/-!
# Separating all approximants using two consecutive denominators
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

variable {b : ℤ} (h : Chain f)
include h

theorem Chain.monotone : Monotone (Q f) := by
  apply monotone_nat_of_le_succ
  intro i
  linarith [qpos f i,h.growth i]

theorem Chain.bracket (hr : Q f k ≤ 4*m) :
    ∃ n, k ≤ n ∧ Q f n ≤ 4*m ∧ 4*(m:ℝ) < Q f (n+1) := by
  have hx := (h.top.eventually (eventually_gt_atTop (4*(m:ℝ)))).exists
  have ht := Nat.find_spec hx
  have hi : k < Nat.find hx := by
    by_contra! hn
    exact ht.not_ge ((h.monotone hn).trans hr)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hx ≠ 0 by omega)
  refine ⟨n,by omega,le_of_not_gt (Nat.find_min hx (by omega)),?_⟩
  rw [hn] at ht
  exact ht

theorem Chain.control (ha : tracks α f) (hr : 0 < m)
    (hs : Q f n ≤ 4*m) (hl : 4*(m:ℝ) < Q f (n+1)) (b : ℤ) :
    Q f n^2 ≤ 32*Q f (n+1)*((m:ℝ)^2*|m*α-b|) := by
  have hi : 0 < (m:ℝ) := by exact_mod_cast hr
  have hj := h.growth (n+1)
  have he : (f (n+1):ℝ) ≠ (b:ℝ)/m := by
    intro hx
    have hg : Q f (n+1) ≤ m := by unfold Q; exact_mod_cast smaller_den hr hx
    linarith
  have hf := ha.away hr he (by linarith)
  linarith only [pow_le_pow_left₀ (qpos _ _).le hs 2,
    mul_le_mul_of_nonneg_left hf (sq_nonneg (m:ℝ))]

omit h in
theorem off_chain (ha : tracks α f) (hr : 0 < m)
    (hs : Q f n ≤ 4*m) (hl : 4*(m:ℝ) < Q f (n+1))
    (he : (f n:ℝ) ≠ (b:ℝ)/m) :
    (m:ℝ) ≤ 8*((m:ℝ)^2*|m*α-b|) := by
  have hi := (ha.away hr he hl.le).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) m)]

end Examples

end Endpoint

end BeyondBox.Pairs
