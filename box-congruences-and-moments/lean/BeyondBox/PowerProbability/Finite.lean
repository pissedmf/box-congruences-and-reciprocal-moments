module

public import BeyondBox.PowerProbability.Drop

/-!
# Uniform estimates in terms of the cardinality of the original set
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Real BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

open scoped ENNReal

variable {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) (hsize : 1 < T.card)

theorem split_set {T : Finset ℕ} (hsize : 1 < T.card) {r : ℕ} (hr : r ∈ T) :
    (T.erase r).Nonempty := by
  rw [← card_pos, card_erase_of_mem hr]
  omega

include hT hsize

/-- The full probability statement for an arbitrary radius.
The argument actually allows every radius up to one. -/
theorem prime_power_probability {r : ℕ} (hr : r ∈ T) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ Y δ : ℝ, 1 ≤ Y → 0 < δ → δ ≤ 1 →
      ∀ γ : UnitAddCircle, volume.real (miss T r Y γ δ) ≤
        C * exp (-a * δ ^ ((↑(T.card - 1 : ℕ) : ℝ)⁻¹) * log Y) := by
  have h := split_set hsize hr
  obtain ⟨a,C,ha,hC,he⟩ := miss_bound
    (fun p hp => hT p (mem_of_mem_erase hp)) h (hT _ hr) (notMem_erase _ _)
  rw [insert_erase hr, card_erase_of_mem hr] at he
  refine ⟨a,C,ha,hC,fun Y δ hY hδ hδ' γ => ?_⟩
  have hu := he Y (δ ^ ((↑(T.card - 1 : ℕ) : ℝ)⁻¹)) hY (by positivity)
    (Real.rpow_le_one hδ.le hδ' (by positivity)) γ
  rw [Real.rpow_inv_natCast_pow hδ.le (by omega : T.card - 1 ≠ 0)] at hu
  exact hu

/-- The uniform bound holds even if only integers supported on `T` are used. -/
theorem uniform_supported_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : ℝ, ∀ᶠ Q in atTop,
      supportedWorst T Q x ≤ C * (log (log Q) / log Q)^(T.card - 1) := by
  obtain ⟨r,hr⟩ := card_pos.mp (Nat.zero_lt_of_lt hsize)
  have h := metric (fun p hp => hT p (mem_of_mem_erase hp)) (split_set hsize hr)
    (hT _ hr) (notMem_erase _ _)
  rwa [insert_erase hr, card_erase_of_mem hr] at h

theorem uniform_metric_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : ℝ, ∀ᶠ Q in atTop,
      Worst T Q x ≤ C * (log (log Q) / log Q)^(T.card - 1) := by
  obtain ⟨r,hr⟩ := card_pos.mp (Nat.zero_lt_of_lt hsize)
  have h := metric_all (fun p hp => hT p (mem_of_mem_erase hp)) (split_set hsize hr)
    (hT _ hr) (notMem_erase _ _)
  rwa [insert_erase hr, card_erase_of_mem hr] at h

theorem uniform_dimension_drop :
    ∃ b : ℝ, 0 < b ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
      dimH (threshold T c) ≤ ENNReal.ofReal (1 - b * c ^ ((↑(T.card - 1 : ℕ) : ℝ)⁻¹)) := by
  obtain ⟨r,hr⟩ := card_pos.mp (Nat.zero_lt_of_lt hsize)
  have h := dimension_drop (fun p hp => hT p (mem_of_mem_erase hp)) (split_set hsize hr)
    (hT _ hr) (notMem_erase _ _)
  rwa [insert_erase hr, card_erase_of_mem hr] at h

end BeyondBox.PowerProbability
