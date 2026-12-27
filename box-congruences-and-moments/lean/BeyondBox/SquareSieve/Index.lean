module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Regular and quintic indices of icosahedral inertia
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Equiv Equiv.Perm

abbrev A5 := alternatingGroup (Fin 5)

/-- In the regular action, the orbits are cosets of the cyclic subgroup. -/
def regularIndex (σ : A5) : ℕ :=
  Nat.card A5 - (Subgroup.zpowers σ).index

/-- Subtract one for each nontrivial cycle from its support length. -/
def quinticIndex (σ : A5) : ℕ :=
  σ.val.cycleType.sum - σ.val.cycleType.card

theorem order_A5 : Nat.card A5 = 60 := by
  unfold A5
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem orbit_formula (σ : A5) :
    (Subgroup.zpowers σ).index * orderOf σ = 60 := by
  rw [← Nat.card_zpowers, Subgroup.index_mul_card, order_A5]

theorem regular_lower {σ : A5} (h : σ ≠ 1) : 30 ≤ regularIndex σ := by
  have hm : orderOf σ ≠ 1 := mt orderOf_eq_one_iff.mp h
  have h2 : 2 ≤ orderOf σ := by have := orderOf_pos σ; omega
  have hle := Nat.mul_le_mul_left (Subgroup.zpowers σ).index h2
  rw [orbit_formula] at hle
  rw [regularIndex, order_A5]
  omega

theorem regular_involution {σ : A5} (h : orderOf σ = 2) : regularIndex σ = 30 := by
  have horb := orbit_formula σ
  rw [h] at horb
  rw [regularIndex, order_A5]
  omega

theorem regular_minimum : IsLeast {d | ∃ σ : A5, σ ≠ 1 ∧ regularIndex σ = d} 30 := by
  obtain ⟨σ,h⟩ := exists_prime_orderOf_dvd_card' (G := A5) 2 (by rw [order_A5]; decide)
  refine ⟨⟨σ, ?_, regular_involution h⟩, ?_⟩
  · intro h1
    rw [h1, orderOf_one] at h
    omega
  · rintro _ ⟨τ,hτ,rfl⟩
    exact regular_lower hτ

theorem involution_cycleType {σ : A5} (h : orderOf σ = 2) :
    σ.val.cycleType = {2,2} := by
  have ho : orderOf σ.val = 2 := (Subgroup.orderOf_coe σ).trans h
  obtain ⟨k, hk⟩ := cycleType_prime_order (show (orderOf σ.val).Prime by rw [ho]; decide)
  rw [ho] at hk
  have hle := σ.val.sum_cycleType_le
  rw [hk, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hle
  have hc : k = 0 ∨ k = 1 := by omega
  rcases hc with rfl | rfl
  · have hswap : σ.val.IsSwap := isSwap_iff_cycleType.mpr (by simpa [Multiset.replicate_succ] using hk)
    have hs := (mem_alternatingGroup.mp σ.property).symm.trans hswap.sign_eq
    exact (by decide : (1 : ℤˣ) ≠ -1) hs |>.elim
  · simpa [Multiset.replicate_succ] using hk

theorem quintic_involution {σ : A5} (h : orderOf σ = 2) : quinticIndex σ = 2 := by
  rw [quinticIndex, involution_cycleType h]
  decide

/-- Multiply tame local discriminant factors in the two actions. -/
theorem tame_powers {n : ℕ} (hn : Squarefree n) (g : ℕ → A5)
    (hg : ∀ p ∈ n.primeFactors, orderOf (g p) = 2) :
    (∏ p ∈ n.primeFactors, p ^ regularIndex (g p)) = n ^ 30 ∧
    (∏ p ∈ n.primeFactors, p ^ quinticIndex (g p)) = n ^ 2 := by
  constructor
  · calc
      _ = ∏ p ∈ n.primeFactors, p ^ 30 := prod_congr rfl fun p hp =>
        congrArg (p ^ ·) (regular_involution (hg p hp))
      _ = _ := by rw [prod_pow _ _ (fun p : ℕ => p), Nat.prod_primeFactors_of_squarefree hn]
  · calc
      _ = ∏ p ∈ n.primeFactors, p ^ 2 := prod_congr rfl fun p hp =>
        congrArg (p ^ ·) (quintic_involution (hg p hp))
      _ = _ := by rw [prod_pow _ _ (fun p : ℕ => p), Nat.prod_primeFactors_of_squarefree hn]

end BeyondBox.SquareSieve
