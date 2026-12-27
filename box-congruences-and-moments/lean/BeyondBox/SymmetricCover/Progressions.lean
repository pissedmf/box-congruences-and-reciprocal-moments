module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Summing damped progressions at tame and wild places
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {x p : ℝ}

theorem hasSum_three {f : ℕ → ℝ} {a b c : ℝ} (hf : ∀ n, 0 ≤ f n)
    (ha : HasSum (fun n => f (n * 3)) a)
    (hb : HasSum (fun n => f (n * 3 + 1)) b)
    (hc : HasSum (fun n => f (n * 3 + 2)) c) :
    HasSum f (a + b + c) := by
  let e := (Equiv.prodComm (Fin 3) ℕ).trans (Nat.divModEquiv 3).symm
  let g : Fin 3 × ℕ → ℝ := f ∘ e
  have hs : Summable g := by
    refine (summable_prod_of_nonneg (f := g) (fun i => hf (e i))).mpr
      ⟨?_, (hasSum_fintype _).summable⟩
    intro i
    fin_cases i
    · exact ha.summable
    · exact hb.summable
    · exact hc.summable
  apply e.hasSum_iff.mp
  change HasSum g _
  rw [hs.hasSum_iff, hs.tsum_prod, tsum_fintype, Fin.sum_univ_three]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ha.tsum_eq hb.tsum_eq) hc.tsum_eq

theorem hasSum_progression (hx : 0 ≤ x) (hlt : x < 1) (r q : ℕ) (hq : 0 < q) :
    HasSum (fun n : ℕ => x ^ (r + q * n)) (x ^ r / (1 - x ^ q)) := by
  simp only [pow_add, pow_mul, div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (pow_nonneg hx q)
    (pow_lt_one₀ hx hlt hq.ne')).mul_left _

theorem hasSum_powers {d : ℕ → ℕ} (hx : 0 ≤ x) (hlt : x < 1) (r q : ℕ) (hq : 0 < q)
    (hd : ∀ n, d n = r + q * n) :
    HasSum (fun n : ℕ => x ^ d n) (x ^ r / (1 - x ^ q)) := by
  simp only [hd]
  exact hasSum_progression hx hlt r q hq

/-- Seventh-root variable used for the local factors. -/
def localX (p : ℝ) : ℝ := p ^ (-(1 / 7 : ℝ))

theorem localX_pos (hp : 0 < p) : 0 < localX p := Real.rpow_pos_of_pos hp _

theorem localX_lt_one (hp : 1 < p) : localX p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)

theorem localX_seven (hp : 0 < p) : localX p ^ 7 = p⁻¹ := by
  rw [localX, ← Real.rpow_mul_natCast hp.le]
  norm_num
  exact Real.rpow_neg_one p

/-- Real depth weight as an integral power. -/
theorem depth_weight (hp : 0 < p) (k n : ℕ) (l : ℝ)
    (h : (n : ℝ) = 7 * k - l) :
    p ^ (-(k : ℝ)) * p ^ ((1 / 7 : ℝ) * l) = localX p ^ n := by
  rw [localX, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, h]
  congr 1
  ring

theorem depth_base (hp : 0 < p) (k : ℕ) :
    p ^ (-(k : ℝ)) = localX p ^ (7 * k) := by
  rw [localX, ← Real.rpow_mul_natCast hp.le]
  congr 1
  push_cast
  ring

end BeyondBox.SymmetricCover
