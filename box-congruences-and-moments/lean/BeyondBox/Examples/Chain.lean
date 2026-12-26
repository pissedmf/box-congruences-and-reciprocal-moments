module

public import BeyondBox.Endpoint.Criterion

/-!
# Rapidly growing chains of adjacent rational numbers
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

structure Chain (f : ℕ → ℚ) : Prop where
  start : (f 0).den = 1
  grow : ∀ n, 4*(f n).den ≤ (f (n+1)).den
  adjacent : ∀ n, |((f (n+1)).num:ℝ)*(f n).den - ((f n).num:ℝ)*(f (n+1)).den| = 1

def Q (f : ℕ → ℚ) (n : ℕ) : ℝ := (f n).den

theorem qpos (f : ℕ → ℚ) (n) : 0 < Q f n := by unfold Q; exact_mod_cast (f n).den_pos

theorem qone (f : ℕ → ℚ) (n) : 1 ≤ Q f n := by
  unfold Q; exact_mod_cast (f n).den_pos

variable (h : Chain f)
include h

theorem Chain.growth (n : ℕ) : 4*Q f n ≤ Q f (n+1) := by
  unfold Q; exact_mod_cast h.grow n

theorem Chain.lower (n : ℕ) : (4:ℝ)^n ≤ Q f n := by
  induction n with
  | zero => rw [pow_zero]; exact qone _ _
  | succ n ih => rw [pow_succ']; exact (by gcongr : 4*4^n ≤ 4*Q f n).trans (h.growth _)

theorem Chain.large : Tendsto f atTop high := by
  rw [high,tendsto_comap_iff]
  apply StrictMono.tendsto_atTop
  apply strictMono_nat_of_lt_succ
  intro n
  change (f n).den < (f (n+1)).den
  have := h.grow n
  have := (f n).den_pos
  omega

theorem Chain.top : Tendsto (Q f) atTop atTop := Endpoint.large.comp h.large

theorem Chain.gap (n) :
    |(f (n+1):ℝ)-(f n:ℝ)| = 1/(Q f n*Q f (n+1)) := by
  have h₁ := (f n).den_pos
  have h₂ := (f (n+1)).den_pos
  rw [Rat.cast_def,Rat.cast_def,div_sub_div _ _ (by positivity) (by positivity),
    abs_div,abs_of_pos (by positivity : (0:ℝ)<(f (n+1)).den*(f n).den),
    mul_comm ((f (n+1)).den:ℝ) ((f n).num:ℝ),h.adjacent,mul_comm]
  rfl

end Examples

end Endpoint

end BeyondBox.Pairs
