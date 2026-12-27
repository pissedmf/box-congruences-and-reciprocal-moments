module

public import BeyondBox.TupleBudgets.Length
public import BeyondBox.TupleBudgets.Price

/-!
# Raw geometry sufficient for both stages of the simultaneous sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

/-- The side lengths are counts of integers in the half-open intervals.
On the largest side the only needed lower bound is log H ≥ L/A. -/
structure Largest (D : Plan) (L A η : ℝ) : Prop where
  bands : D.B = band
  order : D.j = sieveOrder L 6
  extra : D.extra = logPrimes (primeLimit L)
  low : ∀ j ∈ indexedUnion D.L, L^η ≤ (2:ℝ)^j
  high : ∀ j ∈ indexedUnion D.L, (2:ℝ)^(j+1) ≤ L^((1:ℝ)/2)
  positive : 0 < SieveBox.width D
  size : L / A ≤ log (SieveBox.width D)

/-- For an ordinary coordinate the parameter u is L^(αᵢ−η).
The modulus can occur here with no bands and any positive width. -/
structure Other (D : Plan) (L η : ℝ) : Prop where
  bands : D.B = band
  order : D.j = sieveOrder L 6
  extra : D.extra = ∅
  positive : 1 ≤ SieveBox.width D
  low : ∀ j ∈ indexedUnion D.L, L^η ≤ (2:ℝ)^j
  size : (D.L = fun _ => ∅) ∨ ∃ u : ℝ, 1 ≤ u ∧ u ≤ L ∧
    (∀ j ∈ indexedUnion D.L, (2:ℝ)^(j+1) ≤ u) ∧ u * L^η / 2 ≤ log (SieveBox.width D)

variable {ι : Type*} [Fintype ι]

structure Geometry (D : Box ι) (L A η : ℝ) (X : ℕ) : Prop where
  largest : Largest D.large L A η
  others : ∀ i, Other (D.rest i) L η
  products : ∀ y : ι → ℕ, (∀ i, y i ∈ Ico (D.rest i).a (D.rest i).b) →
    0 < (∏ i, y i) ∧ (∏ i, y i) ≤ X

variable {P : ProductInput} {L A η : ℝ} {D : Plan}

theorem Largest.accurate (h : Largest D L A η) (g : LargeScale P L A η) (K : ℕ) :
    D.Accuracy K L⁻¹ := by
  have h₀ := (P.since g.threshold).1
  refine g.all_tests K (h₀.trans (g.low.trans g.mid)) g.high ?_
  exact ⟨h.bands,h.order,h.low,fun j hj => (h.high j hj).trans g.mid,
    h.extra.le,h.positive,g.largest.trans h.size⟩

theorem Other.accurate (h : Other D L η) (g : LargeScale P L A η) (K : ℕ) :
    D.Accuracy K 3 := by
  rcases h.size with hem | ⟨u,hu,hb,hj,hw⟩
  · refine no_tests D K hem h.extra h.positive ?_
    have ht : 0 < log L := zero_lt_one.trans_le g.logLarge
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    rw [h.order,sieveOrder]
    exact (Nat.ceil_pos.mpr (by positivity)).ne'
  refine enlarge_accuracy (g.all_tests K hu hb ?_) ?_
  · refine ⟨h.bands,h.order,h.low,hj,?_,zero_lt_one.trans_le h.positive,g.ordinary hu hw⟩
    rw [h.extra]
    exact empty_subset _
  · have ht : 1 ≤ L := by linarith [g.large]
    exact (inv_le_one_of_one_le₀ ht).trans (by norm_num)

end BeyondBox.TupleBudgets
