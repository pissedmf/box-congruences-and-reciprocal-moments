module

public import BeyondBox.SymmetricCover.EulerRemoval
public import BeyondBox.SymmetricCover.Numerical

/-!
# Restoring the zeta and character products in the accelerated expression
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

abbrev Exponents := List (ℕ × ℤ × ℤ)

def corrections : Exponents → Nat.Primes → ℝ
  | [], _ => 1
  | (j, a, b) :: ts, p =>
      kernel false j p ^ a * (kernel true j p ^ b * corrections ts p)

def restoration : Exponents → ℝ
  | [] => 1
  | (j, a, b) :: ts => restored false j ^ a * (restored true j ^ b * restoration ts)

theorem corrections_omitted {p : Nat.Primes} (hp : omitted p) (ts : Exponents) :
    corrections ts p = 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨j, a, b⟩
    simp only [corrections, ih, kernel, eulerSign, ite_eq_left hp, zero_mul, sub_zero,
      one_zpow, one_mul]

theorem corrections_good {p : Nat.Primes} (hp : ¬omitted p) (ts : Exponents) :
    corrections ts p = pieceProduct (piecesFor (signAt p) ts) (localX p) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨j, a, b⟩
    simp [corrections, ih, kernel, eulerSign, hp, piecesFor, pieceProduct, Piece.argument, Piece.sign]

theorem corrections_pos (p : Nat.Primes) {ts : Exponents} (ht : ∀ t ∈ ts, 8 ≤ t.1) :
    0 < corrections ts p := by
  induction ts with
  | nil => exact zero_lt_one
  | cons t ts ih =>
    rcases t with ⟨j, a, b⟩
    have hj : 8 ≤ j := ht _ List.mem_cons_self
    exact mul_pos (zpow_pos (kernel_pos false hj p) _)
      (mul_pos (zpow_pos (kernel_pos true hj p) _)
        (ih (fun t h => ht t (List.mem_cons_of_mem _ h))))

theorem correction_product {ts : Exponents} (ht : ∀ t ∈ ts, 8 ≤ t.1) :
    HasProd (fun p => (corrections ts p)⁻¹) (restoration ts) := by
  induction ts with
  | nil => simp [corrections, restoration]
  | cons t ts ih =>
    rcases t with ⟨j, a, b⟩
    have hj : 8 ≤ j := ht _ List.mem_cons_self
    simp only [corrections, restoration, mul_inv]
    exact (restore_power false hj a).mul ((restore_power true hj b).mul
      (ih (fun t h => ht t (List.mem_cons_of_mem _ h))))

theorem finiteCutoff : Set.Finite {p : Nat.Primes | p.val ≤ 100000} :=
  (finite_le_nat 100000).preimage (Subtype.val_injective.injOn)

def cutoff : Finset Nat.Primes := finiteCutoff.toFinset

theorem cutoff_mem {p : Nat.Primes} : p ∈ cutoff ↔ p.val ≤ 100000 :=
  finiteCutoff.mem_toFinset

def finiteAdjusted := ∏ p ∈ cutoff, localFactor p * corrections acceleration p

theorem acceleration_min : ∀ t ∈ acceleration, 8 ≤ t.1 := by decide

/-- The only infinite products left to evaluate are zeta and quadratic L-values
at j/7 > 1, all with the three exceptional primes removed. -/
theorem restoration_identity :
    (∏' p, suppliedFactor p) = finiteAdjusted * restoration acceleration := by
  let g (p : Nat.Primes) :=
    if p ∈ cutoff then localFactor p * corrections acceleration p else 1
  have h (p : Nat.Primes) :
      suppliedFactor p = g p * (corrections acceleration p)⁻¹ := by
    by_cases hp : 100000 < p.val
    · have ho : ¬omitted p := by unfold omitted; omega
      simp only [suppliedFactor, g, cutoff_mem, ite_eq_left hp, ite_eq_right (not_le.mpr hp),
        corrections_good ho, one_mul]
    · simp only [suppliedFactor, g, cutoff_mem, ite_eq_right hp, ite_eq_left (not_lt.mp hp),
        mul_assoc, mul_inv_cancel₀ (corrections_pos p acceleration_min).ne', mul_one]
  have hg : HasProd g finiteAdjusted := by
    have he : (∏ p ∈ cutoff, g p) = finiteAdjusted := by
      apply Finset.prod_congr rfl
      intro p hp
      exact ite_eq_left hp
    rw [← he]
    exact hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right hp)
  rw [funext h]
  exact (hg.mul (correction_product acceleration_min)).tprod_eq

theorem interval_of_acceleration {V : ℝ} (hv : V ∈ realInterval)
    (hj : finiteAdjusted * restoration acceleration ∈ adjustedInterval) :
    coefficient V (∏' p, localFactor p) ∈ claimedInterval :=
  coefficient_interval hv (by rwa [restoration_identity])

end BeyondBox.SymmetricCover
