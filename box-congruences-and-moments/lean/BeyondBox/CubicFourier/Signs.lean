module

public import BeyondBox.CubicFourier.Monodromy
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Independent sign characters of cubic permutations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

variable {G I : Type*} [Group G]

theorem character_cancel [Fintype G] (χ : G → ℤ) (h : ∀ a b, χ (a*b) = χ a * χ b)
    (hn : ∃ g, χ g ≠ 1) : ∑ g, χ g = 0 := by
  obtain ⟨g,hg⟩ := hn
  have e : χ g * (∑ x, χ x) = ∑ x, χ x := by
    rw [Finset.mul_sum]
    simp_rw [← h]
    exact Equiv.sum_comp (Equiv.mulLeft g) χ
  exact (mul_eq_zero.mp (show (χ g - 1) * ∑ x, χ x = 0 by
    rw [sub_mul, one_mul, sub_eq_zero, e])).resolve_left (sub_ne_zero.mpr hg)

theorem independent [Fintype G] [Fintype I] (χ : I → G → ℤ)
    (hm : ∀ i a b, χ i (a*b) = χ i a * χ i b)
    (hs : ∀ i g, χ i g = 1 ∨ χ i g = -1)
    (hi : ∀ s : Finset I, s.Nonempty → ∃ g, (∏ i ∈ s, χ i g) ≠ 1)
    (v : I → ℤ) (hv : ∀ i, v i = 1 ∨ v i = -1) : ∃ g, ∀ i, χ i g = v i := by
  classical
  have hsum : ∑ g, ∏ i, (χ i g + v i) = (Fintype.card G : ℤ) * ∏ i, v i := by
    simp_rw [Finset.prod_add]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro s _ hs'
      rw [← Finset.sum_mul]
      have he := character_cancel (fun g => ∏ i ∈ s, χ i g)
        (fun a b => by simp only [hm, Finset.prod_mul_distrib]) (hi s (ne_empty_iff_nonempty.mp hs'))
      exact mul_eq_zero.mpr (.inl he)
  by_contra! bad
  have hz : ∑ g, ∏ i, (χ i g + v i) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    obtain ⟨i,hi'⟩ := bad g
    exact Finset.prod_eq_zero (mem_univ i) (by
      have h := hs i g
      have h' := hv i
      omega)
  have hne : (Fintype.card G : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_ne_zero hne (Finset.prod_ne_zero_iff.mpr (fun i _ => by
    have := hv i
    omega))) (hsum.symm.trans hz)

variable {L : Type*} [Field L]

def vand (x : Fin 3 → L) := (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2)

theorem vand_ne {x : Fin 3 → L} (hx : Function.Injective x) : vand x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide)))
    (sub_ne_zero.mpr (hx.ne (by decide)))) (sub_ne_zero.mpr (hx.ne (by decide)))

theorem sign_cube (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → L) :
    (vand (x ∘ σ) = vand x ∧ σ ^ 3 = 1) ∨
    (vand (x ∘ σ) = -vand x ∧ ∃ c, ∀ a, (σ ^ 3) a = a ↔ a = c) := by
  have h01 := σ.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := σ.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := σ.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have h : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
      (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) := by omega
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · left
    constructor
    · simp only [vand, Function.comp_apply, a, b, c]
    · ext t
      fin_cases t <;> simp [pow_succ, Equiv.Perm.mul_apply, a, b, c]
  · left
    constructor
    · simp only [vand, Function.comp_apply, a, b, c]
      ring
    · ext t
      fin_cases t <;> simp [pow_succ, Equiv.Perm.mul_apply, a, b, c]
  · left
    constructor
    · simp only [vand, Function.comp_apply, a, b, c]
      ring
    · ext t
      fin_cases t <;> simp [pow_succ, Equiv.Perm.mul_apply, a, b, c]
  · right
    refine ⟨?_, 0, fun t => ?_⟩
    · simp only [vand, Function.comp_apply, a, b, c]
      ring
    · fin_cases t <;> simp [pow_succ, Equiv.Perm.mul_apply, a, b, c]
  · right
    refine ⟨?_, 1, fun t => ?_⟩
    · simp only [vand, Function.comp_apply, a, b, c]
      ring
    · fin_cases t <;> simp [pow_succ, Equiv.Perm.mul_apply, a, b, c]
  · right
    refine ⟨?_, 2, fun t => ?_⟩
    · simp only [vand, Function.comp_apply, a, b, c]
      ring
    · fin_cases t <;> simp [pow_succ, Equiv.Perm.mul_apply, a, b, c]

end BeyondBox.CubicFourier
