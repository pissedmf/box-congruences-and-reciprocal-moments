module

public import BeyondBox.AdjacentWeights.Products

/-!
# The power scales and their floor inequalities
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
open Real Filter

def root (q : ℕ) := (q : ℝ)^(1/31 : ℝ)
def side (q : ℕ) := ⌊root q ^ 20⌋₊
def targets (q : ℕ) := ⌊root q ^ 9⌋₊

/-- Finite scale inequalities. The explicit lower cutoff absorbs constants in
the exceptional-set count. -/
structure Scale (q H K : ℕ) (P : ℝ) : Prop where
  large : (10 : ℝ)^12 ≤ P
  eq : (q : ℝ) = P^31
  hh : (H : ℝ) ≤ P^20
  hl : P^20 ≤ 2 * H
  kh : (K : ℝ) ≤ P^9
  kl : P^9 ≤ 2 * K

variable {q H K : ℕ} {P : ℝ}

theorem root_pow (q : ℕ) (m : ℕ) :
    root q ^ m = (q : ℝ)^((m : ℝ)/31) := by
  rw [root,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

theorem root_eq (q : ℕ) : (q : ℝ) = root q ^ 31 := by
  rw [root_pow]
  norm_num

theorem eventual_scale :
    ∀ᶠ q : ℕ in atTop, Scale q (side q) (targets q) (root q) := by
  have tend : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 31 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually (eventually_ge_atTop ((10 : ℝ)^12))] with q hq
  have h : 2 ≤ root q := by linarith
  have hf (n : ℕ) (hn : 1 ≤ n) : root q ^ n ≤ 2 * ⌊root q ^ n⌋₊ := by
    have hu : root q ≤ root q ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ root q by linarith) hn
    linarith [Nat.lt_floor_add_one (root q ^ n)]
  have hp : 0 ≤ root q := by linarith
  exact ⟨hq,root_eq q,Nat.floor_le (by positivity),hf 20 (by decide),
    Nat.floor_le (by positivity),hf 9 (by decide)⟩

namespace Scale

variable (s : Scale q H K P)
include s

theorem one : 1 ≤ P := by linarith [s.large]
theorem pos : 0 < P := zero_lt_one.trans_le s.one
theorem big : 1 < P := by linarith [s.large]
theorem hp : 0 < (H : ℝ) := by
  have := s.pos
  linarith [s.hl,show 0 < P^20 by positivity]

theorem kp : 0 < (K : ℝ) := by
  have := s.pos
  linarith [s.kl,show 0 < P^9 by positivity]

theorem qp : 0 < (q : ℝ) := by
  have := s.pos
  rw [s.eq]
  positivity

theorem hq : H < q := by
  have h : (H : ℝ) < q := s.hh.trans_lt (s.eq.symm ▸
    pow_lt_pow_right₀ s.big (show 20 < 31 by decide))
  exact_mod_cast h

theorem kq : K < q := by
  have h : (K : ℝ) < q := s.kh.trans_lt (s.eq.symm ▸
    pow_lt_pow_right₀ s.big (show 9 < 31 by decide))
  exact_mod_cast h

theorem product : H * K < q := by
  have := s.pos
  have h : (H : ℝ) * K < q := by
    rw [s.eq]
    refine (mul_le_mul s.hh s.kh (by positivity) (by positivity)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ s.big (by decide)
  exact_mod_cast h

end Scale

end

end BeyondBox.AdjacentWeights
