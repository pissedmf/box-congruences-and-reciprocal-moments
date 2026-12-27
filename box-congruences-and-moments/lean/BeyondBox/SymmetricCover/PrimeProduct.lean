module

public import BeyondBox.SymmetricCover.Profiles
public import BeyondBox.SymmetricCover.WildFactors

/-!
# Absolute convergence and positivity of the explicit product
-/

@[expose] public section

noncomputable section

open Filter BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SymmetricCover

def signAt (p : Nat.Primes) : Bool :=
  letI : Fact p.val.Prime := ⟨p.prop⟩
  if p.val = 31 then true else decide (legendreSym p.val 31 = -1)

def localFactor (p : Nat.Primes) : ℝ :=
  if p.val = 2 then rawTwo
  else if p.val = 3 then rawThree
  else good (if signAt p then -1 else 1) (localX p)

def rootNumbers (p : Nat.Primes) := rootCounts (if signAt p then 0 else 2)

theorem localFactor_profile {p : Nat.Primes} (h₂ : p.val ≠ 2) (h₃ : p.val ≠ 3) :
    localFactor p = goodIntegral p (1 / 7) explicitData.cycle (rootNumbers p) := by
  rw [localFactor, ite_eq_right h₂, ite_eq_right h₃, rootNumbers,
    profile_integral (by exact_mod_cast p.prop.one_lt)]
  cases h : signAt p <;> norm_num

theorem localFactor_positive (p : Nat.Primes) : 0 < localFactor p := by
  by_cases h₂ : p.val = 2
  · rw [localFactor, ite_eq_left h₂]
    exact rawTwo_pos
  by_cases h₃ : p.val = 3
  · rw [localFactor, ite_eq_right h₂, ite_eq_left h₃]
    exact rawThree_pos
  rw [localFactor_profile h₂ h₃]
  exact good_pos (by exact_mod_cast p.prop.two_le) (by norm_num) (by norm_num) _ _

theorem explicit_euler :
    Summable (fun p => |localFactor p - 1|) ∧ Multipliable localFactor ∧
      0 < ∏' p, localFactor p := by
  refine positive_product (ω := 1 / 7) (by norm_num) (by norm_num)
    explicitData.cycle rootNumbers 4 localFactor_positive ?_
  let a : Nat.Primes := ⟨2, by decide⟩
  let b : Nat.Primes := ⟨3, by decide⟩
  filter_upwards [(Set.finite_singleton a).compl_mem_cofinite,
    (Set.finite_singleton b).compl_mem_cofinite] with p hp hp'
  have h₂ : p.val ≠ 2 := fun e => hp (Set.mem_singleton_iff.mpr (Subtype.ext e))
  have h₃ : p.val ≠ 3 := fun e => hp' (Set.mem_singleton_iff.mpr (Subtype.ext e))
  refine ⟨localFactor_profile h₂ h₃, ?_⟩
  rw [Fin.sum_univ_three, rootNumbers]
  cases h : signAt p <;> norm_num [rootCounts]

theorem thirty_one_factor (p : Nat.Primes) (h : p.val = 31) :
    localFactor p = good (-1) (localX 31) := by
  have e : (p : ℝ) = 31 := by exact_mod_cast h
  have hs : signAt p = true := by unfold signAt; simp [h]
  rw [localFactor, hs, e]
  norm_num [h]

theorem localFactor_character (p : ℕ) [Fact p.Prime] (h₂ : p ≠ 2) (h₃ : p ≠ 3)
    (h31 : p ≠ 31) :
    localFactor ⟨p, Fact.out⟩ = good (legendreSym p 31) (localX p) := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hz : ((31 : ℤ) : ZMod p) ≠ 0 := by
    exact_mod_cast ZMod.prime_ne_zero p 31 h31
  rcases legendreSym.eq_one_or_neg_one p hz with h | h <;> simp [localFactor, signAt, h, h₂, h₃, h31]

end BeyondBox.SymmetricCover
