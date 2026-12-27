module

public import BeyondBox.SiftTuples.Discard
public import BeyondBox.SiftTuples.Failure

/-!
# Explicit model estimates for the full Euler weight
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open scoped Function

variable {ι : Type*} [Fintype ι] [Nonempty ι] {U : Finset ℕ} {P : ι → Finset ℕ}
  {a b : ι → ℕ} {w C q r : ℕ} {s : ℤ}

/-- Numerical data used in passing from the finite comparison to the full weight.
The intervals are (a i,b i]. The cap C may be increased at will. -/
structure ModelData (P : ι → Finset ℕ) (U : Finset ℕ) (a b : ι → ℕ) (w C q r : ℕ)
    (s : ℤ) where
  prime : ∀ i, ∀ p ∈ P i, Nat.Prime p
  hab : ∀ i, a i ≤ b i
  cap : 0 < C
  localData : ∀ i, CoordinateData (P i) (a i) (b i) C
  common : ∀ i, U ⊆ P i
  firstPrimes : initial w ⊆ U
  cutoffPos : 0 < w
  shift : s ≠ 0
  large : s.natAbs ≤ w
  modulus : 0 < q
  admissible : q.Coprime s.natAbs
  productSize : q * (∏ i, b i) < 2 ^ r
  modulusSize : q < 2 ^ r
  wtSmall : eulerError w r 4 ≤ 1/2
  seriesSmall : eulerError w r (2 * (Fintype.card ι : ℝ)) ≤ 1/2

namespace ModelData

variable (D : ModelData P U a b w C q r s)

include D in
theorem common_prime : ∀ p ∈ U, Nat.Prime p := by
  let i := Classical.arbitrary ι
  exact fun p hp => D.prime i p (D.common i hp)

def absoluteError :=
  volume a b * (2 * eulerError w r 4 * mertensProduct w) +
    mertensProduct w * boxError a b (fun i => (D.localData i).error)

def seriesError (n w r : ℕ) :=
  2 * eulerError w r (2 * (n:ℝ)) * mertensProduct w

/-- Arbitrary finite marginal, including a projection to a subset of the primes
or an event involving all signs. -/
theorem joint {γ : Type*} (A : Finset γ) (f : Evidence ι U C → γ) :
    (∑ y ∈ A, |push (box a b) (fun x => f (separate D.common C (record P C x)).1)
        (modelOnBox q s) y -
      volume a b * singularSeries q s (Fintype.card ι) *
        push univ f (jointLaw (localKinds U q s) (fun _ => True)) y|) ≤
      D.absoluteError + volume a b *
        (mertensProduct w * (8 * (Fintype.card ι:ℝ) / w) + seriesError (Fintype.card ι) w r) := by
  have hp := D.common_prime
  have hm := (mertensProduct_pos w).le
  have hv := box_weight_error hp D.firstPrimes D.admissible D.common D.hab
    (fun i => (D.localData i).bcap) D.cutoffPos D.shift D.large D.modulus D.productSize D.wtSmall
  have hx := small_model D.prime D.hab D.cap D.localData D.common (localKinds U q s)
    (cutoff w) (shift_kept q D.shift D.large) (singularSeries q s (Fintype.card ι))
    A f (modelOnBox q s) hm (partialWeight_bound hp D.firstPrimes _) hv
  refine hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (volume_nonneg D.hab)))
  · exact mul_le_mul (partialSeries_bound hp D.firstPrimes _ _) (cutoff_tilt U _ D.cutoffPos)
      (by unfold tiltCost; positivity) hm
  · exact series_error hp D.firstPrimes D.admissible D.cutoffPos D.shift D.large
      D.modulus D.modulusSize _ D.seriesSmall

/-- The unprojected count has no change-of-law penalty. -/
theorem plain :
    |(∑ x ∈ box a b, modelOnBox q s x) - volume a b * singularSeries q s (Fintype.card ι)| ≤
      D.absoluteError + volume a b * seriesError (Fintype.card ι) w r := by
  have hp := D.common_prime
  have hv := box_weight_error hp D.firstPrimes D.admissible D.common D.hab
    (fun i => (D.localData i).bcap) D.cutoffPos D.shift D.large D.modulus D.productSize D.wtSmall
  have hx := plain_model D.prime D.hab D.cap D.localData D.common (localKinds U q s)
    (cutoff w) (singularSeries q s (Fintype.card ι)) (modelOnBox q s) (mertensProduct_pos w).le
    (partialWeight_bound hp D.firstPrimes _) hv
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (series_error hp D.firstPrimes D.admissible D.cutoffPos D.shift D.large
      D.modulus D.modulusSize _ D.seriesSmall) (volume_nonneg D.hab)))

/-- Relative failure mass. The fair-share factor multiplies the error from
truncating the series and the error from the Mertens band approximations. -/
theorem failure {J ρ : Type*} [Fintype ρ] (B : ∀ i, J → Finset ↥(P i \ U))
    (L : ι → ρ → Finset J) (K : ℕ) (e : ι → J → ℝ)
    (hb : ∀ i, Pairwise (Disjoint on B i)) (hd : ∀ i, Pairwise (Disjoint on L i))
    (he : ∀ i, ∀ j ∈ univ.biUnion (L i), |2 * bandDensity (B i) j - 1| ≤ e i j)
    (hs : ∑ i, (2 * ∑ j ∈ univ.biUnion (L i), e i j) ≤ 1/2) :
    |(∑ x ∈ box a b with fails D.common C B L K x, modelOnBox q s x) -
      volume a b * singularSeries q s (Fintype.card ι) * fairShare L K| ≤
      D.absoluteError + volume a b *
        (mertensProduct w * bandError L e + seriesError (Fintype.card ι) w r) * fairShare L K := by
  have hp := D.common_prime
  have hv := box_weight_error hp D.firstPrimes D.admissible D.common D.hab
    (fun i => (D.localData i).bcap) D.cutoffPos D.shift D.large D.modulus D.productSize D.wtSmall
  have hx := failure_model D.prime D.hab D.cap D.localData D.common (localKinds U q s)
    (cutoff w) (singularSeries q s (Fintype.card ι)) (modelOnBox q s) (mertensProduct_pos w).le
    (partialWeight_bound hp D.firstPrimes _) hv B L K e hb hd he hs
  have hn : 0 ≤ bandError L e := mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => mul_nonneg (by norm_num)
      (sum_nonneg fun j hj => (abs_nonneg _).trans (he i j hj)))
  have hf : 0 ≤ fairShare L K := prod_nonneg fun _ _ => prod_nonneg fun _ _ => by
    unfold listShare
    positivity
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (partialSeries_bound hp D.firstPrimes _ _) hn)
      (series_error hp D.firstPrimes D.admissible D.cutoffPos D.shift D.large
        D.modulus D.modulusSize _ D.seriesSmall)) (volume_nonneg D.hab)) hf))

end ModelData

end BeyondBox.SiftTuples
