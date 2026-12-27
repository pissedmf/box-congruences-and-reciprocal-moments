module

public import BeyondBox.PowerProbability.Finite
public import BeyondBox.PowerProbability.Winning
public import BeyondBox.PowerProbability.Equidistribution
public import BeyondBox.UniformLittlewood.LogRate

/-!
# Uniform Littlewood approximation with one or more primes
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

open scoped Topology

/-- Exact logarithmic exponent for the restricted problem. The upper
bound and pointwise covering obstruction meet after taking logarithms. -/
theorem exact_supported_exponent {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p)
    (hsize : 1 < T.card) :
    ∀ᵐ x : ℝ, Tendsto
      (fun Q : ℝ => log (supportedWorst T Q x) / log (log Q))
      atTop (𝓝 (1 - (T.card : ℝ))) := by
  obtain ⟨r,hr⟩ := card_pos.mp (Nat.zero_lt_of_lt hsize)
  obtain ⟨C,hC,h⟩ := metric (fun p hp => hT p (mem_of_mem_erase hp))
    (split_set hsize hr) (hT _ hr) (notMem_erase _ _)
  filter_upwards [h] with x hx
  have he := supported_exponent (T.erase r) (hT _ hr) (notMem_erase _ _) x hC hx
  rw [insert_erase hr, card_erase_of_mem hr, Nat.cast_sub hsize.le, Nat.cast_one,
    neg_sub] at he
  exact he

end BeyondBox.PowerProbability
