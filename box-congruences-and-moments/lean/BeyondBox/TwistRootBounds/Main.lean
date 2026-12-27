module

public import BeyondBox.TwistRootBounds.Lift
public import BeyondBox.TwistRootBounds.Affine
public import BeyondBox.TwistRootBounds.Subpower

/-!
# Projective root bound for the one-point sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRootBounds

open BeyondBox.TwistFrames

variable {A B : ℤ}

theorem prime_power_bound (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (rootSet A B (p ^ k)).card ≤ 1 + 3 * (disc A B).natAbs ^ 2 * (disc A B).natAbs := by
  rw [projective_card A B hp hk, ← pow_mul]
  exact add_le_add le_rfl (affine_bound (A := A) (B := B) hd hp (by omega))

theorem root_bound (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcrt : ∀ u : ℕ, 0 < u → (rootSet A B u).card =
      ∏ p ∈ u.primeFactors, (rootSet A B (p ^ (u.factorization p))).card) :
    RootBound A B := by
  intro ε he
  let L := 1 + 3 * (disc A B).natAbs ^ 2 * (disc A B).natAbs
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by unfold L; omega)
  obtain ⟨C, hc, h⟩ := subpower hl he
  refine ⟨C, hc, ?_⟩
  intro u hu
  rw [hcrt u hu, Nat.cast_prod]
  refine le_trans ?_ (h u hu)
  apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpk := hpp.factorization_pos_of_dvd hu.ne' (Nat.dvd_of_mem_primeFactors hp)
  exact_mod_cast prime_power_bound hd hpp hpk

end BeyondBox.TwistRootBounds
