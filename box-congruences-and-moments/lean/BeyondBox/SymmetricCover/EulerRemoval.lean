module

public import BeyondBox.SymmetricCover.PrimeProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# The zeta and character Euler products away from the three exceptional primes
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

def omitted (p : Nat.Primes) := p.val = 2 ∨ p.val = 3 ∨ p.val = 31

/-- The false flag is the constant character. The true flag is quadratic. -/
def eulerSign (χ : Bool) (p : Nat.Primes) : ℝ :=
  if omitted p then 0 else if χ && signAt p then -1 else 1

def kernel (χ : Bool) (j : ℕ) (p : Nat.Primes) :=
  1 - eulerSign χ p * localX p ^ j

/-- The reciprocal Euler product, at the argument j/7. -/
def restored (χ : Bool) (j : ℕ) := (∏' p, kernel χ j p)⁻¹

theorem sign_bound (χ : Bool) (p : Nat.Primes) : |eulerSign χ p| ≤ 1 := by
  unfold eulerSign
  split_ifs <;> norm_num

theorem kernel_bound (χ : Bool) (j : ℕ) (p : Nat.Primes) :
    |kernel χ j p - 1| ≤ localX p ^ j := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have hx := pow_nonneg (localX_pos hp).le j
  rw [kernel, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg hx]
  exact mul_le_of_le_one_left hx (sign_bound χ p)

theorem kernel_pos (χ : Bool) {j : ℕ} (hj : 8 ≤ j) (p : Nat.Primes) : 0 < kernel χ j p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  have hx := (localX_pos (lt_trans zero_lt_one hp)).le
  have he := (kernel_bound χ j p).trans_lt (pow_lt_one₀ hx (localX_lt_one hp) (by omega))
  linarith [(abs_lt.mp he).1]

theorem kernel_prod (χ : Bool) {j : ℕ} (hj : 8 ≤ j) :
    Multipliable (kernel χ j) ∧ 0 < (∏' p, kernel χ j p) := by
  have h : -(1 / 7 : ℝ) * (j : ℝ) < -1 := by
    linarith [show (8 : ℝ) ≤ j by exact_mod_cast hj]
  have hs : Summable (fun p => kernel χ j p - 1) := by
    apply (Nat.Primes.summable_rpow.mpr h).of_norm_bounded
    intro p
    have hp : (0 : ℝ) ≤ p := by positivity
    rw [Real.norm_eq_abs, Real.rpow_mul_natCast hp]
    exact kernel_bound χ j p
  have hl : Summable (fun p => Real.log (kernel χ j p)) := by
    convert Real.summable_log_one_add_of_summable hs using 1
    ext p
    rw [add_sub_cancel]
  refine ⟨Real.multipliable_of_summable_log (kernel_pos χ hj) hl, ?_⟩
  rw [← Real.rexp_tsum_eq_tprod (kernel_pos χ hj) hl]
  exact Real.exp_pos _

private theorem hasProd_zpow {ι : Type*} {f : ι → ℝ} {x : ℝ} (hf : HasProd f x)
    (hx : 0 < x) (w : ℤ) : HasProd (fun p => (f p) ^ w) (x ^ w) := by
  cases w with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hf.pow (n + 1)).inv₀ (pow_pos hx _).ne'

theorem restore_power (χ : Bool) {j : ℕ} (hj : 8 ≤ j) (w : ℤ) :
    HasProd (fun p => (kernel χ j p ^ w)⁻¹) (restored χ j ^ w) := by
  obtain ⟨hm, hp⟩ := kernel_prod χ hj
  rw [restored, inv_zpow]
  exact (hasProd_zpow hm.hasProd hp w).inv₀ (zpow_pos hp w).ne'

/-- On odd primes outside the exceptional set the quadratic sign is (31/p). -/
theorem eulerSign_character {p : ℕ} [Fact p.Prime] (h₂ : p ≠ 2) (h₃ : p ≠ 3)
    (h31 : p ≠ 31) : eulerSign true ⟨p, Fact.out⟩ = legendreSym p 31 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hz : ((31 : ℤ) : ZMod p) ≠ 0 := by
    exact_mod_cast ZMod.prime_ne_zero p 31 h31
  rcases legendreSym.eq_one_or_neg_one p hz with h | h <;>
    simp [eulerSign, omitted, signAt, h, h₂, h₃, h31]

end BeyondBox.SymmetricCover
