module

public import BeyondBox.MarkedComparison.SieveProducts
public import BeyondBox.SiftTuples.Brun

/-!
# From progression errors to a designated-prime sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

/-- Absolute progression discrepancy, summed over the relevant reduced moduli.
For an interval of primes P this is the prime-count form of the maximal
Bombieri--Vinogradov input after partial summation. -/
def progressionError (P : Finset ℕ) (d : ℕ) (s : ℤ) (level : ℕ) : ℝ :=
  ∑ e ∈ (Icc 1 level).filter (fun e => e.Coprime (d * s.natAbs)),
    |((P.filter fun p => bad d s e p).card : ℝ) - (P.card : ℝ) / Nat.totient e|

def omitted (P S : Finset ℕ) (d : ℕ) (s : ℤ) (j : ℕ) : ℝ :=
  P.card * ((∑ q ∈ active S d s, density q) ^ j / (j.factorial : ℝ))

def survivors (P S : Finset ℕ) (d : ℕ) (s : ℤ) :=
  P.filter fun p => ∀ q ∈ active S d s, ¬bad d s q p

theorem progressionError_nonneg (P : Finset ℕ) (d : ℕ) (s : ℤ) (level : ℕ) :
    0 ≤ progressionError P d s level := sum_nonneg fun _ _ => abs_nonneg _

theorem omitted_nonneg (P S : Finset ℕ) (d : ℕ) (s : ℤ) (j : ℕ)
    (hs : ∀ q ∈ S, q.Prime) : 0 ≤ omitted P S d s j := by
  have h : 0 ≤ ∑ q ∈ active S d s, density q := sum_nonneg fun _ hq =>
    (density_mem (hs _ (mem_filter.mp hq).1)).1
  unfold omitted
  positivity

theorem designated_sieve (P S : Finset ℕ) (d : ℕ) (s : ℤ) (j : ℕ)
    {w : ℕ} (hs : ∀ q ∈ S, q.Prime) (hw : 1 ≤ w) (hbound : ∀ q ∈ S, q ≤ w) :
    |((survivors P S d s).card : ℝ) -
      P.card * ∏ q ∈ active S d s, (1 - density q)| ≤
      progressionError P d s (w ^ j) + omitted P S d s j := by
  let C := (active S d s).powerset.filter fun T => T.card ≤ j
  let f (e : ℕ) := |((P.filter fun p => bad d s e p).card : ℝ) - (P.card : ℝ) / Nat.totient e|
  have ht {T : Finset ℕ} (h : T ∈ C) := mem_powerset.mp (mem_filter.mp h).1
  have hT {T : Finset ℕ} (h : T ∈ C) : ∀ q ∈ T, q.Prime :=
    fun q hq => hs q (mem_filter.mp (ht h hq)).1
  have hi : Set.InjOn modulus ↑C := by
    intro T hT' U hU' he
    exact (modulus_factorization (hT hT')).symm.trans
      ((congrArg Nat.primeFactors he).trans (modulus_factorization (hT hU')))
  refine (SiftTuples.brun P (active S d s) (bad d s) density (P.card : ℝ) j
    (fun q hq => density_mem (hs q (mem_filter.mp hq).1)) (by positivity)).trans ?_
  refine add_le_add ?_ le_rfl
  calc
    _ = ∑ T ∈ C, f (modulus T) := by
      refine sum_congr rfl fun T h => ?_
      have he : (P.filter fun p => ∀ q ∈ T, bad d s q p) =
          (P.filter fun p => bad d s (modulus T) p) := by
        exact filter_congr (fun p _ => (modulus_dvd (hT h) (shift s (d * p))).symm)
      rw [he, modulus_density (hT h)]
      exact congrArg abs (by rw [div_eq_mul_inv])
    _ = ∑ e ∈ C.image modulus, f e := (sum_image hi).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
      intro e he
      obtain ⟨T,h,rfl⟩ := mem_image.mp he
      exact modulus_range hs hw hbound (ht h) (mem_filter.mp h).2

end BeyondBox.MarkedComparison
