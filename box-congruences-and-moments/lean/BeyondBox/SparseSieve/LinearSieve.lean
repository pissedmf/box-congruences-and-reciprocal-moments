module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree

/-!
# Dimension-one sieve inputs with the Mertens normalization
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real

/-- Sifting only removes primes strictly below the cutoff. -/
def rough (z : ℝ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, z ≤ (p : ℝ)

variable {ι : Type}

/-- The same integer may occur at several indices. -/
def sift (s : Finset ι) (Q : ι → ℕ) (z : ℝ) : Finset ι :=
  s.filter (fun i => rough z (Q i))

/-- Absolute error for the divisibility count. -/
def remainder (s : Finset ι) (Q : ι → ℕ) (Y : ℝ) (d : ℕ) : ℝ :=
  |((s.filter fun i => d ∣ Q i).card : ℝ) - Y / d|

/-- An upper bound for the usual remainder sum. The argument `m` may be 1
or a prime omitted from the sieve. -/
def cost (s : Finset ι) (Q : ι → ℕ) (Y D : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (Nat.Coprime m), remainder s Q Y d
/-- Lower linear sieve, using Mertens' product theorem and the first branch of
the lower sieve function. -/
def LowerSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Z : ℝ, ∀ {ι : Type} (s : Finset ι) (Q : ι → ℕ)
    (Y D z : ℝ) (m : ℕ), (∀ i ∈ s, 0 < Q i) → 0 ≤ Y → Z ≤ z → 1 < z →
    2 < log D / log z → log D / log z ≤ 4 → 1 < D → 0 < m → rough z m →
    Y * 2 / log D * (log (log D / log z - 1) - ε) - cost s Q Y D m ≤
      ((sift s Q z).card : ℝ)

/-- Upper linear sieve with the same normalization. -/
def UpperSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Z : ℝ, ∀ {ι : Type} (s : Finset ι) (Q : ι → ℕ)
    (Y D z : ℝ) (m : ℕ), (∀ i ∈ s, 0 < Q i) → 0 ≤ Y → Z ≤ z → 1 < z →
    1 ≤ log D / log z → log D / log z ≤ 3 → 1 < D → 0 < m → rough z m →
    ((sift s Q z).card : ℝ) ≤ Y * 2 / log D * (1 + ε) + cost s Q Y D m

theorem rough_one (z : ℝ) : rough z 1 := by simp [rough]

theorem rough_prime {z : ℝ} {p : ℕ} (hp : p.Prime) (hz : z ≤ (p : ℝ)) :
    rough z p := by simpa [rough, hp.primeFactors] using hz

@[simp] theorem cost_one (s : Finset ι) (Q : ι → ℕ) (Y D : ℝ) :
    cost s Q Y D 1 = ∑ d ∈ Icc 1 ⌊D⌋₊, remainder s Q Y d := by simp [cost]

theorem sift_anti {z w : ℝ} (hw : w ≤ z) (s : Finset ι) (Q : ι → ℕ) :
    sift s Q z ⊆ sift s Q w :=
  by
    intro i hi
    obtain ⟨h, hr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h, fun p hp => hw.trans (hr p hp)⟩

/-- If the residual level falls below the cutoff, sieve only to that level.
Mertens' formula cancels the cutoff from the main term in this normalization. -/
theorem UpperSieve.relax (h : UpperSieve) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : ℝ, ∀ {ι : Type} (s : Finset ι) (Q : ι → ℕ)
      (Y D z : ℝ) (m : ℕ), (∀ i ∈ s, 0 < Q i) → 0 ≤ Y → Z ≤ z → 1 < z →
      Z ≤ D → log D / log z ≤ 3 → 1 < D → 0 < m → rough z m →
      ((sift s Q z).card : ℝ) ≤ Y * 2 / log D * (1 + ε) + cost s Q Y D m := by
  obtain ⟨Z, hZ⟩ := h ε hε
  refine ⟨Z, ?_⟩
  intro α s Q Y D z m hpos hY hz hz' hD hs hD' hm hr
  rcases le_total z D with hle | hle
  · apply hZ s Q Y D z m hpos hY hz hz' _ hs hD' hm hr
    exact (one_le_div (log_pos hz')).mpr (log_le_log (by linarith) hle)
  · have he := div_self (log_pos hD').ne'
    refine le_trans (Nat.cast_le.mpr (card_le_card (sift_anti hle s Q))) ?_
    exact hZ s Q Y D D m hpos hY hD hD' he.ge (by rw [he]; norm_num) hD' hm
      (fun p hp => hle.trans (hr p hp))

end BeyondBox.SparseSieve
