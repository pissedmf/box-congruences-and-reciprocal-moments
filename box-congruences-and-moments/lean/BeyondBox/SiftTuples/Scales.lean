module

public import BeyondBox.SiftTuples.Budget
public import BeyondBox.SiftTuples.Box

/-!
# Uniform logarithmic errors for the complete valuation and sign tensor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Real

/-- Sufficient scale inequalities stated before the sieve is performed.
The reciprocal sum can be controlled by Mertens, the signed summatory error
by Humphries, and the remaining inequalities by the choice of parameters. -/
theorem budget_of_growth {P : Finset ℕ} {b D j : ℕ} {δ s H L A R F : ℝ}
    (hm : reciprocalMass P ≤ R * log L)
    (hr : log D + j * log (1 + (P.card:ℝ)) + (A + 2*R)*log L ≤ log H)
    (hb : log b ≤ log H + F * log L)
    (hδ : log δ ≤ -(A + 3*R + F)*log L)
    (hj : (A + 4*R)*log L ≤ j * log 2)
    (hs : (A + 6*R)*log L ≤ s * log D) :
    LogBudget P b D j δ s H L A := by
  constructor <;> linarith

variable {ι : Type*} [Fintype ι] {P : ι → Finset ℕ} {a b : ι → ℕ} {C : ℕ}

/-- The subinterval endpoints and the outer box lengths are kept separate. -/
structure UniformData (d : ∀ i, CoordinateData (P i) (a i) (b i) C)
    (H : ι → ℝ) (L A : ℝ) : Prop where
  length : ∀ i, 0 < H i
  major : ∀ i, (b i : ℝ) - a i ≤ H i
  right : ∀ i, 0 < b i
  rate : ∀ i, 0 < (d i).δ
  conditions : ∀ i, LogBudget (P i) (b i) (d i).D (d i).j (d i).δ (d i).s (H i) L A

theorem box_log_bound (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p)
    (hab : ∀ i, a i ≤ b i)
    (d : ∀ i, CoordinateData (P i) (a i) (b i) C)
    {H : ι → ℝ} {L A : ℝ} (hL : 0 < L) (u : UniformData d H L A) :
    boxError a b (fun i => (d i).error) ≤
      12 * (Fintype.card ι : ℝ) * (∏ i, H i) * L ^ (-A) := by
  have h₀ (i : ι) : 0 ≤ b i - (a i:ℝ) := sub_nonneg.mpr (by exact_mod_cast hab i)
  calc
    _ ≤ ∑ _i : ι, 12 * (∏ i, H i) * L ^ (-A) := by
      refine sum_le_sum fun i _ => ?_
      have hx := comparison_saving (hp i) (hab i) (u.right i) (d i).dpos
        (u.rate i) (u.length i) hL (u.major i) (u.conditions i)
      have hy : (∏ j ∈ univ.erase i, (b j - (a j:ℝ))) ≤ ∏ j ∈ univ.erase i, H j :=
        prod_le_prod₀ (fun j _ => h₀ j) (fun j _ => u.major j)
      have hi := u.length i
      refine (mul_le_mul hx hy (prod_nonneg fun j _ => h₀ j) (by positivity)).trans_eq ?_
      rw [← mul_prod_erase _ H (mem_univ i)]
      ring
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

theorem tensor_log_bound (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p)
    (hab : ∀ i, a i ≤ b i) (d : ∀ i, CoordinateData (P i) (a i) (b i) C)
    {H : ι → ℝ} {L A : ℝ} (hL : 0 < L) (u : UniformData d H L A) :
    (∑ x, |push (box a b) (record P C) (fun _ => 1) x -
      volume a b * baseLaw P C x|) ≤
        12 * (Fintype.card ι : ℝ) * (∏ i, H i) * L ^ (-A) := by
  refine le_trans (unweighted_box hp hab ?_) (box_log_bound hp hab d hL u)
  intro i
  exact coordinate_comparison (hp i) (hab i) (d i).bcap (d i).dpos (d i).cap
    (d i).nonneg (d i).input (d i).range (d i).rankin (d i).primePower

end BeyondBox.SiftTuples
