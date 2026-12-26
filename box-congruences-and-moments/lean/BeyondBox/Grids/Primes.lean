module

public import BeyondBox.Grids.Batch
public import Mathlib.NumberTheory.Chebyshev

/-!
# Sufficient prime grids from Mathlib's elementary Chebyshev estimates
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Hyperbola (congr complete_row)
namespace Grids

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

def primes (P : ℕ) := ((Ioc 0 (8*P)).filter Nat.Prime) \ ((Ioc 0 P).filter Nat.Prime)

theorem prime_mem (h : p ∈ primes P) : p.Prime ∧ P < p ∧ p ≤ 8*P := by
  rw [primes,Finset.mem_sdiff,mem_filter,mem_Ioc,mem_filter,mem_Ioc] at h
  exact ⟨h.1.2,lt_of_not_ge (fun he => h.2 ⟨⟨h.1.1.1,he⟩,h.1.2⟩),h.1.1.2⟩

theorem prime_upper (P : ℕ) : (primes P).card ≤ 8*P := by
  have ht : primes P ⊆ segmentN (8*P) := fun i hi =>
    mem_Icc.mpr ⟨(prime_mem hi).1.pos,(prime_mem hi).2.2⟩
  exact (card_le_card ht).trans_eq (segment_card _)

theorem prime_lower :
    ∀ᶠ P : ℕ in atTop, (P:ℝ) ≤ (primes P).card*log (8*P) := by
  have hl : ∀ᶠ x : ℝ in atTop, 100*log x ≤ √x := by
    filter_upwards [tendsto_log_atTop.eventually
      (Thin.absorb (c:=100) (by norm_num : (0:ℝ)<1/2) zero_lt_one),
      eventually_gt_atTop (0:ℝ)] with x h hx
    rw [sqrt_eq_rpow,rpow_def_of_pos hx,mul_comm (log x)]
    exact h.trans_eq (one_mul _)
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [(ht.const_mul_atTop (by norm_num : (0:ℝ)<8)).eventually hl,
    ht.eventually (eventually_ge_atTop (10:ℝ))] with P h hp
  change 100*log (8*(P:ℝ)) ≤ √(8*P) at h
  change 10 ≤ (P:ℝ) at hp
  have h₁ := Chebyshev.theta_ge (8*P)
  push_cast at h₁
  have h₂ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) P)
  rw [show log 4 = 2*log 2 by convert log_pow (2:ℝ) 2 using 1; norm_num] at h₂
  have h₃ : log (8*(P:ℝ)+1) ≤ log (8*P)+log 2 := by
    rw [← log_mul (by positivity) (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have h₄ := mul_le_mul_of_nonneg_left h (sqrt_nonneg (8*P))
  have h₅ := sq_sqrt (by positivity : 0 ≤ 8*(P:ℝ))
  have h₆ : √(8*(P:ℝ)) ≤ 8*P := by nlinarith
  have hθ : (P:ℝ) ≤ Chebyshev.theta ↑(8*P:ℕ)-Chebyshev.theta P := by
    push_cast
    linarith [log_two_lt_d9,mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg P)]
  have hs : (Ioc 0 P).filter Nat.Prime ⊆ (Ioc 0 (8*P)).filter Nat.Prime :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
  unfold Chebyshev.theta at hθ
  rw [Nat.floor_natCast,Nat.floor_natCast,← sum_sdiff_eq_sub hs] at hθ
  refine hθ.trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p h
  exact log_le_log (by exact_mod_cast (prime_mem h).1.pos) (by exact_mod_cast (prime_mem h).2.2)

theorem batches (hd : 2 ≤ d) (hR : 1 ≤ R) : Nonempty (Batch d R) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨P,hp,h₁,h₂,h₃,h₄⟩ := (prime_lower.and
    ((ht.eventually (eventually_ge_atTop (100*scale d*R))).and
    (((tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (R^2))).and
    ((ht.eventually (eventually_ge_atTop (80000*scale d^2*R))).and
    (ht.eventually (eventually_ge_atTop (1:ℝ))))))).exists
  refine ⟨⟨P,primes P,(P:ℝ)^d,rfl,fun _ => prime_mem,hp,h₁,?_,h₂,hd,hR⟩⟩
  change 80000*scale d^2*R ≤ (P:ℝ) at h₃
  change 1 ≤ (P:ℝ) at h₄
  refine le_trans ?_ (pow_le_pow_right₀ h₄ hd)
  have hr : 0 < R := by linarith
  have h₅ : ((primes P).card:ℝ) ≤ 8*P := by exact_mod_cast prime_upper P
  linarith [mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 10000*scale d^2*R),
    mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg P)]

end Grids

end Correlation

end BeyondBox.Pairs
