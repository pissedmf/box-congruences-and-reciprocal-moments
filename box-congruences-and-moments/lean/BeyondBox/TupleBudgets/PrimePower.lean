module

public import BeyondBox.SiftTuples.Reorder
public import BeyondBox.LocalTitchmarsh.Weighted

/-!
# One charge for all higher prime powers in the exceptional domain
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

open BeyondBox.LocalTitchmarsh
open scoped ArithmeticFunction.vonMangoldt

variable {ι : Type*} [Fintype ι] {Ω : Finset (Option ι → ℕ)}
  {s : ℤ} {X : ℕ} {L : ℝ}

/-- Here X is a natural upper bound for products and shifted values.
The logarithm L uses the real box scales without rounding. -/
structure Support (Ω : Finset (Option ι → ℕ)) (s : ℤ) (X : ℕ) (L : ℝ) : Prop where
  pos : 0 < X
  lower : L ≤ log X
  upper : log X ≤ (6/5) * L
  base : ∀ x ∈ Ω, (∏ i, x i) ∈ Ioc 0 X
  shifted : ∀ x ∈ Ω, shiftedValue s x ∈ Ioc 0 X
  distance : ∀ x ∈ Ω, L / 2 ≤ log (shiftedValue s x)

theorem Support.value (h : Support Ω s X L) (x : Ω) :
    ((tupleProduct x : ℤ) + s).natAbs = shiftedValue s x.val := by
  have hp := (mem_Ioc.mp (h.shifted x.val x.prop)).1
  unfold shiftedValue at hp ⊢
  rw [Fintype.prod_option] at hp ⊢
  unfold tupleProduct
  omega

theorem Support.prime (h : Support Ω s X L) (x : Ω)
    (hx : Nat.Prime ((tupleProduct x : ℤ) + s).natAbs) :
    mangoldtValue s x.val ≤ 2 * L := by
  rw [h.value] at hx
  rw [mangoldtValue, ArithmeticFunction.vonMangoldt_apply_prime hx]
  have h₁ := log_le_log (by exact_mod_cast hx.pos : (0:ℝ)<shiftedValue s x.val)
    (by exact_mod_cast (mem_Ioc.mp (h.shifted _ x.prop)).2 : (shiftedValue s x.val:ℝ) ≤ X)
  linarith [h.upper, log_natCast_nonneg X]

theorem power_budget (ι : Type*) [Fintype ι] :
    ∀ᶠ L : ℝ in atTop, ∀ {s X} {Ω : Finset (Option ι → ℕ)}, Support Ω s X L →
      (∑ x : Ω, |mangoldtValue s x.val - orderedPrime s x.val|) ≤ exp (3*L/4) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (higher_prime_powers_eventually (Option ι) (by norm_num : (0:ℝ)<1/8))
  filter_upwards [eventually_ge_atTop (N:ℝ)] with L hL
  intro s X Ω h
  have hx : (0:ℝ) < X := by exact_mod_cast h.pos
  have hn : N ≤ X := by
    exact_mod_cast (show (N:ℝ) ≤ X by linarith [h.lower, log_le_sub_one_of_pos hx])
  refine le_trans (le_of_eq (sum_attach Ω (fun x => |mangoldtValue s x - orderedPrime s x|)))
    ((hN _ hn s Ω h.base h.shifted).trans ?_)
  rw [Real.rpow_def_of_pos hx,exp_le_exp]
  linarith [h.upper]

theorem higher_charge (h : Support Ω s X L)
    (hp : (∑ x : Ω, |mangoldtValue s x.val - orderedPrime s x.val|) ≤ exp (3*L/4))
    (A : Finset Ω) :
    (∑ x ∈ A with ¬Nat.Prime ((tupleProduct x : ℤ) + s).natAbs, mangoldtValue s x.val) ≤
      exp (3*L/4) := by
  refine le_trans ?_ hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (A.filter fun x => ¬Nat.Prime ((tupleProduct x : ℤ) + s).natAbs))
    (fun x _ _ => abs_nonneg _))
  refine sum_le_sum fun x hx => ?_
  have hn := (mem_filter.mp hx).2
  rw [h.value] at hn
  rw [orderedPrime,primeLog,ite_eq_right hn,sub_zero]
  exact le_abs_self _

end BeyondBox.TupleBudgets
