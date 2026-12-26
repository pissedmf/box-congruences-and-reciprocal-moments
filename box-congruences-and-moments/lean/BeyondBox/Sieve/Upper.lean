module

public import BeyondBox.Sieve.Multiplicity

/-!
# A finite upper sieve with a discrepancy for all multiples
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

namespace Sieve

variable {S W t : Finset ℕ} {w m k : ℕ} {A E : ℝ}

def Distribution (W : Finset ℕ) (A E : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → |((multiples W d).card:ℝ) - A / d| ≤ E

theorem estimate (h : Distribution W A E) (hm : 0 < m) (ht : ∀ p ∈ t, Nat.Prime p) :
    (-1:ℝ)^t.card * (multiples W (m * radical t)).card ≤
      A/m * (∏ p ∈ t, -(p:ℝ)⁻¹) + E := by
  have hp : 0 < radical t := prod_pos (fun p h => (ht p h).pos)
  have he := h _ (Nat.mul_pos hm hp)
  have hx : ∏ p ∈ t, -(p:ℝ)⁻¹ = (-1:ℝ)^t.card * (radical t:ℝ)⁻¹ := by
    rw [signs,prod_inv_distrib,radical,Nat.cast_prod]
  rw [hx]
  have ht' : (-1:ℝ)^t.card *
      ((multiples W (m * radical t)).card - A / ↑(m * radical t)) ≤ E := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact he
  rw [Nat.cast_mul,div_mul_eq_div_div] at ht'
  simp only [div_eq_mul_inv] at ht' ⊢
  linarith

theorem raw (h : Distribution W A E) (hA : 0 ≤ A) (hm : 0 < m) (hp : ∀ p ∈ S, Nat.Prime p)
    (hk : Even k) (hsize : 3 * mass S ≤ k * log 2) :
    ((avoid W S m).card:ℝ) ≤ A/m * (2 * exp (-mass S)) + (subsets S k).card * E := by
  have hr (p) (hp' : p ∈ S) : (p:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast (hp p hp').one_lt.le)⟩
  have h₁ := upper_main hr k hsize
  refine (filtered W m hp hk).trans ?_
  have hi (t) (ht : t ∈ subsets S k) := estimate h hm (t := t)
    (fun p hpt => hp p (mem_powerset.mp (mem_filter.mp ht).1 hpt))
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl

end Sieve

end BeyondBox.Pairs
