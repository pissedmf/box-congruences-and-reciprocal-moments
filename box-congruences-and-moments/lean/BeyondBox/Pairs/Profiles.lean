module

public import BeyondBox.Pairs.Mertens

/-!
# Uniformity in all permitted bin counts from reciprocal sums alone
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier Divisor PrimeSum
open scoped ContDiff

namespace Buckets

variable {B : Buckets BoxIndex} {q D : ℝ}

def lower (q : ℝ) (j : BoxIndex) := exp (q * level j)
def upper (q : ℝ) (j : BoxIndex) := exp (q * (level j+1))

structure Quality (B : Buckets BoxIndex) (q D : ℝ) : Prop where
  accurate : ∀ j, Accurate (B.primes j) (lower q j) (upper q j) D
  large : 2 < exp q
  enough : 17*D+3 ≤ allowance * (q-D)
  error : 9998*D ≤ 2*q

theorem transform (B : Buckets BoxIndex) (n : BoxIndex → ℕ) (j : BoxIndex) (z : ℝ) :
    ((B.model n).bins j).oscillation (2*z) =
      oscillate (B.primes j) z / mass (B.primes j) := by
  rw [oscillate,sum_div,sum_subtype _ (p := fun p => p ∈ B.primes j) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun p _ => ?_
  change (p.val:ℝ)⁻¹ / mass (B.primes j) * cos (2*z*(log p.val/2)) = _
  rw [show 2*z*(log p.val/2) = z*log p.val by ring,div_mul_eq_mul_div]

namespace Quality

variable (h : B.Quality q D)
include h

theorem masses (j : BoxIndex) : |mass (B.primes j) - q| ≤ D := by
  have hs := (h.accurate j).start
  rw [upper,lower,log_exp,log_exp,show q*(level j+1) - q*level j = q by ring] at hs
  exact hs

theorem total : B.totalMass ≤ 10000*q := by
  have hh := sum_le_sum (s := univ) (fun j _ => (sub_le_iff_le_add'.mp
    ((abs_le.mp (h.masses j)).2)))
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  rw [show Fintype.card BoxIndex = 9998 from Fintype.card_fin _] at hh
  unfold totalMass
  push_cast at hh
  linarith [h.error]

theorem admissible (n : BoxIndex → ℕ) (hn : ∀ j, 1.999*q ≤ n j) :
    (B.model n).Admissible q := by
  refine ⟨hn,?_⟩
  intro j z hl hu
  have hq : 0 < q := exp_lt_exp.mp (by rw [exp_zero]; linarith [h.large])
  have he : exp q ≤ lower q j :=
    exp_le_exp.mpr (le_mul_of_one_le_right hq.le (by unfold level; simp))
  have hw := (h.accurate j).uniform
    (show 1 ≤ |z| * lower q j from le_trans (by linarith [h.large]) hl.le)
    (hu.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  have hp : 0 ≤ allowance := by unfold allowance; positivity
  rw [transform,abs_div,abs_of_pos (B.pos j),div_le_iff₀ (B.pos j)]
  exact hw.trans (h.enough.trans (mul_le_mul_of_nonneg_left
    (by linarith [(abs_le.mp (h.masses j)).1]) hp))

end Quality

end Buckets

end BeyondBox.Pairs
