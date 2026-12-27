module

public import BeyondBox.ProductDensity.Paths
public import BeyondBox.DigitMatrix.Digits
public import BeyondBox.RandomOscillation.Series
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite prefix probabilities and the digit matrix interface
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory BeyondBox.ProductDensity BeyondBox.DigitMatrix
open scoped Classical

namespace BeyondBox.RandomOscillation

variable {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
  {ν : Measure (ℕ → D)} [IsProbabilityMeasure ν] {n m : ℕ} {C h : ℝ}

def word (n : ℕ) (d : ℕ → D) : Fin n → D := fun i => d i.val

def wp (ν : Measure (ℕ → D)) (n : ℕ) (u : Fin n → D) : ℝ := ν.real (cyl n u)

omit [MeasurableSpace D] [MeasurableSingletonClass D] in
lemma word_fiber (u : Fin n → D) : word n ⁻¹' {u} = cyl n u := by
  ext d
  exact funext_iff

omit [IsProbabilityMeasure ν] [MeasurableSingletonClass D] in
lemma wp_nonneg (u : Fin n → D) : 0 ≤ wp ν n u := measureReal_nonneg

lemma sum_wp (s : Finset (Fin n → D)) :
    (∑ u ∈ s, wp ν n u) = ν.real (word n ⁻¹' (s : Set (Fin n → D))) := by
  have hm (u : Fin n → D) : MeasurableSet (word n ⁻¹' {u}) := by
    rw [word_fiber]
    exact measurable_cyl n u
  simp only [wp, ← word_fiber]
  exact sum_measureReal_preimage_singleton _ fun u _ => hm u

variable [Fintype D]

lemma sum_wp_one (ν : Measure (ℕ → D)) [IsProbabilityMeasure ν] (n : ℕ) :
    (∑ u, wp ν n u) = 1 := by rw [sum_wp]; simp

lemma wp_prefix (hν : Prefix ν C h) (n : ℕ) : PrefixBound (wp ν n) C h := by
  intro t ht u
  rw [sum_wp]
  refine (measureReal_mono ?_).trans (hν t (fun i => u (Fin.castLE ht i)))
  intro d hd i
  exact (mem_filter.mp hd).2 (Fin.castLE ht i) i.isLt

def rowWords (n : ℕ) (w : Fin m → ℕ → D) := fun i => word n (w i)

omit [MeasurableSpace D] [MeasurableSingletonClass D] [Fintype D] in
lemma rowWords_fiber (u : Fin m → Fin n → D) :
    rowWords n ⁻¹' {u} = Set.univ.pi (fun i => cyl n (u i)) := by
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, rowWords, word,
    cyl, Set.mem_ofPred_eq, funext_iff]

abbrev rows (ν : Measure (ℕ → D)) (m : ℕ) := Measure.pi (fun _ : Fin m => ν)

omit [Fintype D] in
/-- The row law can be completely arbitrary within each row. Only
independence between rows is used to evaluate the prefix atoms. -/
lemma rows_le_sum {A : Set (Fin m → ℕ → D)} (s : Finset (Fin m → Fin n → D))
    (hs : ∀ w ∈ A, rowWords n w ∈ s) :
    (rows ν m).real A ≤ ∑ u ∈ s, ∏ i, wp ν n (u i) := by
  have hm (u : Fin m → Fin n → D) : MeasurableSet (rowWords n ⁻¹' {u}) := by
    rw [rowWords_fiber]
    exact MeasurableSet.univ_pi fun _ => measurable_cyl _ _
  have hf (u : Fin m → Fin n → D) :
      (rows ν m).real (rowWords n ⁻¹' {u}) = ∏ i, wp ν n (u i) := by
    simp only [rowWords_fiber, wp, rows, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← hf]
  rw [sum_measureReal_preimage_singleton s (fun u _ => hm u)]
  exact measureReal_mono hs

omit [MeasurableSpace D] [MeasurableSingletonClass D] [Fintype D] in
lemma token_eq_entry (v : D ↪ ℝ) (dif : Bool) (d : ℕ → D) (k : Fin n) :
    token v dif d k.val = entry v dif (word n d) k := by
  unfold token entry word
  split <;> simp_all

omit [MeasurableSpace D] [MeasurableSingletonClass D] [Fintype D] in
lemma scalar_eq_dot (v : D ↪ ℝ) (dif : Bool) (w : Fin m → ℕ → D) (ξ : Fin m → ℝ)
    (k : Fin n) : scalar v dif w ξ k.val = V v dif (rowWords n w) k ⬝ᵥ ξ := by
  simp only [scalar, dotProduct, token_eq_entry v dif _ k, V, rowWords]

end BeyondBox.RandomOscillation
