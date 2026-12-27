module

public import BeyondBox.SymmetricCover.Adjusted
public import BeyondBox.SymmetricCover.Enclosure
public import BeyondBox.SymmetricCover.PrimeProduct
public import BeyondBox.SymmetricCover.Tail

/-!
# Isolation of the analytic tail and the remaining interval inputs
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

def beyond : Set Nat.Primes := {p | 100000 < p.val}

def highFactor (p : Nat.Primes) :=
  beyond.mulIndicator (fun q => adjusted (signAt q) (localX q)) p

/-- The product left after removing the very small adjusted tail. At the
large primes it contains only the zeta and character corrections. -/
def suppliedFactor (p : Nat.Primes) :=
  if 100000 < p.val then (pieceProduct (piecesFor (signAt p) acceleration) (localX p))⁻¹
  else localFactor p

theorem adjusted_tail :
    Multipliable highFactor ∧ 0 < (∏' p, highFactor p) ∧
      |Real.log (∏' p, highFactor p)| ≤ 1 / (10 : ℝ) ^ 22 := by
  let f (p : Nat.Primes) := adjusted (signAt p) (localX p)
  have h (p : beyond) : 0 < f p ∧ |Real.log (f p)| ≤ 100000000 * localX p.val ^ 50 := by
    have hp : 100000 < p.val.val := p.property
    exact adjusted_bound _ (high_x (by exact_mod_cast hp : (100000 : ℝ) < p.val)).1
  have ha := tail_factor (fun p : beyond => p.val.val)
    (fun _ _ he => Subtype.ext (Subtype.ext he)) (fun p => p.property)
    (fun p => f p) (fun p => (h p).1) (fun p => (h p).2)
  change Multipliable (beyond.mulIndicator f) ∧ 0 < (∏' p, beyond.mulIndicator f p) ∧
    |Real.log (∏' p, beyond.mulIndicator f p)| ≤ _
  rw [← multipliable_subtype_iff_mulIndicator, ← tprod_subtype]
  exact ha

theorem supplied_eq (p : Nat.Primes) :
    suppliedFactor p = localFactor p / highFactor p := by
  by_cases hp : 100000 < p.val
  · rw [suppliedFactor, ite_eq_left hp, highFactor, Set.mulIndicator_of_mem (show p ∈ beyond from hp)]
    have e : good (signValue (signAt p)) (localX p) = localFactor p := by
      rw [localFactor, ite_eq_right (by omega : p.val ≠ 2),
        ite_eq_right (by omega : p.val ≠ 3)]
      rfl
    rw [adjusted, e, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (localFactor_positive p).ne',
      one_mul]
  · rw [suppliedFactor, ite_eq_right hp, highFactor,
      Set.mulIndicator_of_notMem (show p ∉ beyond from hp), div_one]

theorem product_split :
    (∏' p, localFactor p) = (∏' p, suppliedFactor p) * (∏' p, highFactor p) := by
  obtain ⟨ha, hp, -⟩ := adjusted_tail
  rw [funext supplied_eq, explicit_euler.2.1.tprod_div₀ ha hp.ne', div_mul_cancel₀ _ hp.ne']

/-- The two interval memberships remain numerical inputs. In particular
the local tail estimate is independent of the numerical evaluation library. -/
theorem coefficient_interval {V : ℝ} (hv : V ∈ realInterval)
    (hj : (∏' p, suppliedFactor p) ∈ adjustedInterval) :
    coefficient V (∏' p, localFactor p) ∈ claimedInterval := by
  obtain ⟨-, hp, he⟩ := adjusted_tail
  rw [product_split]
  exact finite_to_enclosure hv hj hp he

end BeyondBox.SymmetricCover
