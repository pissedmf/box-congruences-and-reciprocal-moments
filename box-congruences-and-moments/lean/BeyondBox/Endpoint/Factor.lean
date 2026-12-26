module

public import BeyondBox.Endpoint.Weight

/-!
# Local estimates for the density and the square-root moment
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

theorem gprime (hp : p.Prime) : 3/2 ≤ g p := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : 1/2 ≤ weight p := by
    rw [weight,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one,
      le_div_iff₀ (by linarith)]
    linarith
  have hs : ({1,p} : Finset ℕ) ⊆ p.divisors := by
    simp [insert_subset_iff,Nat.mem_divisors,hp.ne_zero]
  have he := sum_le_sum_of_subset_of_nonneg (f:=weight) hs fun i _ _ => weight_nn i
  rw [sum_insert (by simp [hp.ne_one.symm]),sum_singleton,
    show weight 1 = 1 by simp [weight]] at he
  unfold g
  linarith

theorem cap (hp : p.Prime) (n : ℕ) (h : 0 < H) (ht : (√(p:ℝ))⁻¹*H ≤ H-1) :
    inverse (p^n) ≤ H := by
  have hh (i : ℕ) : √((p:ℝ)^i) = √(p:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i hi => rw [pow_succ,sqrt_mul (by positivity),hi,pow_succ]
  rw [inverse,Nat.divisors_prime_pow hp,sum_map]
  simp only [Function.Embedding.coeFn_mk,Nat.cast_pow,hh,← inv_pow]
  let a := (√(p:ℝ))⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  change a*H ≤ H-1 at ht
  have hu : a < 1 := by
    apply lt_of_mul_lt_mul_right _ h.le
    linarith
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
  rw [geom_sum_mul_neg]
  nlinarith [pow_nonneg ha (n+1)]

def loss (p : ℕ) : ℝ := if p < 121 then 256 else 1

theorem loss_one (p : ℕ) : 1 ≤ loss p := by unfold loss; split <;> norm_num

theorem local_bound (hp : p.Prime) (hn : 0 < n) :
    inverse (p^n)^4 ≤ loss p*g (p^n) := by
  have hp' := hp.pos
  have hu : 3/2 ≤ g (p^n) := (gprime hp).trans
    (gmono (by positivity) (dvd_pow_self _ hn.ne'))
  have hi : 0 ≤ inverse (p^n) := sum_nonneg fun _ _ => by positivity
  have he : (0:ℝ)< p := by exact_mod_cast hp.pos
  unfold loss
  split
  · have ht : 4/3 ≤ √(p:ℝ) := (le_sqrt (by norm_num) he.le).mpr
      (by linarith [show (2:ℝ) ≤ p by exact_mod_cast hp.two_le])
    have hv := cap hp n (by norm_num : (0:ℝ)<4) (by
      rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]; linarith)
    linarith [pow_le_pow_left₀ hi hv 4]
  rename_i hn'
  have ht : 11 ≤ √(p:ℝ) := (le_sqrt (by norm_num) he.le).mpr
    (by norm_num; exact_mod_cast le_of_not_gt hn')
  have hv := cap hp n (by norm_num : (0:ℝ)<11/10) (by
    rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]; linarith)
  linarith [pow_le_pow_left₀ hi hv 4]

end Endpoint

end BeyondBox.Pairs
