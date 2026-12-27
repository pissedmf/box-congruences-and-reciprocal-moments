module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Radical loss on a family of nonzero integral values
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real UniqueFactorizationMonoid

variable {A : Type*}

/-- The family is indexed only by arguments with nonzero value.
`F` records the absolute value. The fixed cost is logarithmic. -/
structure Growth (height : A → ℝ) (F : A → ℕ) (n : ℕ) where
  one_le : ∀ x, 1 ≤ height x
  pos : ∀ x, 0 < F x
  cost : ℝ
  nonneg : 0 ≤ cost
  upper : ∀ x, log (F x) ≤ (n : ℝ) * log (height x) + cost

/-- The small-radical weight in the manuscripts. -/
def weight (height : A → ℝ) (F : A → ℕ) (n : ℕ) (x : A) : ℝ :=
  height x ^ n / ((radical (F x) : ℕ) : ℝ)

/-- The logarithmic difference between the truncated count and canonical height. -/
def score (height : A → ℝ) (F : A → ℕ) (n j : ℕ) (x : A) : ℝ :=
  log (radical (F x) : ℕ) - ((n : ℝ) - j) * log (height x)

/-- Uniform count with two upper bounds. The heights need not be comparable. -/
def Density (height : A → ℝ) (F : A → ℕ) (n j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h b : ℝ, 0 ≤ h → 0 ≤ b →
    ∀ S : Finset A, (∀ x ∈ S, log (height x) ≤ h ∧ score height F n j x ≤ b) →
      (S.card : ℝ) ≤ C * exp (b + ε * h)

/-- Pointwise lower bound on the logarithmic difference. -/
def Pointwise (height : A → ℝ) (F : A → ℕ) (n j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
    ∀ x, -(ε * log (height x)) - D ≤ score height F n j x

/-- The uniform bound on finite subfamilies implies finiteness. -/
theorem finite_of_card_bound {U : Set A} {B : ℝ}
    (h : ∀ S : Finset A, (∀ x ∈ S, x ∈ U) → (S.card : ℝ) ≤ B) : U.Finite := by
  by_contra hU
  obtain ⟨m, hm⟩ := exists_nat_gt B
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq (show U.Infinite from hU) m
  exact hm.not_ge (hcard ▸ h S fun _ hx => hS hx)

variable {height : A → ℝ} {F : A → ℕ} {n j : ℕ}

theorem Growth.height_pos (g : Growth height F n) (x : A) : 0 < height x :=
  lt_of_lt_of_le zero_lt_one (g.one_le x)

theorem Growth.log_nonneg (g : Growth height F n) (x : A) : 0 ≤ log (height x) :=
  Real.log_nonneg (g.one_le x)

theorem Growth.radical_le (g : Growth height F n) (x : A) :
    log (radical (F x) : ℕ) ≤ log (F x) := by
  apply Real.log_le_log (by exact_mod_cast Nat.radical_pos _)
  exact_mod_cast Nat.radical_le_self_iff.mpr (g.pos x).ne'

theorem Growth.score_le (g : Growth height F n) (x : A) :
    score height F n j x ≤ (j : ℝ) * log (height x) + g.cost := by
  unfold score
  linarith only [(g.radical_le x).trans (g.upper x)]

theorem Growth.weight_pos (g : Growth height F n) (x : A) : 0 < weight height F n x :=
  div_pos (pow_pos (g.height_pos x) _) (by exact_mod_cast Nat.radical_pos _)

theorem Growth.log_weight (g : Growth height F n) (x : A) :
    log (weight height F n x) = (j : ℝ) * log (height x) - score height F n j x := by
  have hr : 0 < ((radical (F x) : ℕ) : ℝ) := by exact_mod_cast Nat.radical_pos _
  rw [weight, log_div (pow_pos (g.height_pos x) n).ne' hr.ne', log_pow, score]
  ring

/-- The pointwise assertion expressed using multiplicative heights. -/
theorem Pointwise.bound (hp : Pointwise height F n j) (g : Growth height F n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, weight height F n x ≤ C * height x ^ ((j : ℝ) + ε) := by
  obtain ⟨D, -, hd⟩ := hp ε he
  refine ⟨exp D, exp_pos _, fun x => ?_⟩
  have hx := g.height_pos x
  rw [← log_le_log_iff (g.weight_pos x) (by positivity), g.log_weight (j := j),
    log_mul (exp_pos _).ne' (rpow_pos_of_pos hx _).ne', log_exp, log_rpow hx]
  linarith only [hd x]

/-- The logarithm of the radical is the sum at distinct prime contacts. -/
theorem log_radical (m : ℕ) :
    log (radical m : ℕ) = ∑ p ∈ m.primeFactors, log (p : ℝ) := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod]
  exact log_prod fun p hp => by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'

end BeyondBox.RadicalBound
