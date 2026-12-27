module

public import BeyondBox.DivisorPoisson.Poisson
public import BeyondBox.DivisorPoisson.Extract
public import BeyondBox.RandomOscillation.Expansion

/-!
# Independent counts and the Fourier transform in selected blocks
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open DivisorProfile MeasureTheory RandomOscillation
open scoped NNReal

abbrev Blocks (J : ℕ) := Fin J → Finset ℕ

variable {J : ℕ} (P : Blocks J)

def allPrimes : Finset ℕ := univ.biUnion P

def rate (s : Finset ℕ) (p : ↥s) : ℝ≥0 := (p.val:ℝ≥0)⁻¹

def harmonic (s : Finset ℕ) : ℝ := ∑ p ∈ s, (p:ℝ)⁻¹

theorem rate_total (s : Finset ℕ) : (∑ p, (rate s p:ℝ)) = harmonic s := by
  simp only [harmonic, rate, NNReal.coe_inv, NNReal.coe_natCast]
  exact sum_attach s (fun n => (n:ℝ)⁻¹)

abbrev BlockSpace (s : Finset ℕ) := ↥s → ℕ

abbrev Space := ∀ j, BlockSpace (P j)

def independent : Measure (Space P) := Measure.pi (fun j => counts (rate (P j)))

instance : IsProbabilityMeasure (independent P) := by
  unfold independent
  infer_instance

def blockFT (s : Finset ℕ) (r : ℕ) (X : ℝ) (v : BlockSpace s) (t : ℝ) :=
  ∏ p, (letter r (Real.log p.val / Real.log X) t)^(v p)

def modelFT (r : ℕ) (X : ℝ) (v : Space P) (t : ℝ) := ∏ j, blockFT (P j) r X (v j) t

theorem block_shift (s : Finset ℕ) (r : ℕ) (X : ℝ) (v : BlockSpace s) :
    ∃ A, Shift A (blockFT s r X v) := by
  refine ⟨_, Shift.prod univ
    (H := fun p t => (letter r (Real.log p.val / Real.log X) t)^v p)
    (S := fun p => v p * (r/2 * |Real.log p.val / Real.log X| : ℝ)) ?_⟩
  exact fun _ _ => (shift_letter _ _).pow _

theorem model_shift (r : ℕ) (X : ℝ) (v : Space P) :
    ∃ A, Shift A (modelFT P r X v) := by
  choose A hA using fun j => block_shift (P j) r X (v j)
  exact ⟨_, Shift.prod univ (S := A) (H := fun j => blockFT (P j) r X (v j))
    (fun j _ => hA j)⟩

def hit (n : ℕ) : Space P := fun _ p => if p.val ∣ n then 1 else 0

theorem hit_model_eq (r : ℕ) (X : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hP : ∀ j p, p ∈ P j → p.Prime)
    (hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin J))) P) :
    modelFT P r X (hit P n) = picked (allPrimes P) r X n := by
  funext t
  have hs : selected (allPrimes P) n = (allPrimes P).filter (fun p => p ∣ n) := by
    ext p
    simp only [selected, mem_filter, mem_inter, Nat.mem_primeFactors]
    constructor
    · exact fun h => ⟨h.2,h.1.2.1⟩
    · rintro ⟨h,h'⟩
      obtain ⟨j,-,hj⟩ := mem_biUnion.mp h
      exact ⟨⟨hP j p hj,h',hn⟩,h⟩
  rw [picked, hs, prod_filter, allPrimes, prod_biUnion hd]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_attach]
  refine prod_congr rfl fun p _ => ?_
  simp only [hit]
  split <;> simp

theorem model_columns (r : ℕ) (X : ℝ) {m : ℕ} (ξ : Fin m → ℝ)
    (v : Space P) :
    (∏ i, modelFT P r X v (ξ i)) =
      ∏ j, ∏ q, (∏ i, letter r (Real.log q.val / Real.log X) (ξ i))^(v j q) := by
  unfold modelFT blockFT
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_comm]
  exact prod_congr rfl fun q _ => prod_pow _ _ _

end BeyondBox.DivisorPoisson
