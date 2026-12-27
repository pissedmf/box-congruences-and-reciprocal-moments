module

public import BeyondBox.LocalTitchmarsh.Clipping
public import BeyondBox.SiftTuples.Model

/-!
# From the finite geometric calculation to arbitrary atoms of the infinite law
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι] {P : ι → Finset ℕ} {U : Finset ℕ}
    {C : ℕ} {k : U → Kind} {a b : ι → ℕ} {v : (ι → ℕ) → ℝ}

omit [Fintype ι] in
theorem clipped_record (h : ∀ i, U ⊆ P i) (x : ι → ℕ) (hx : ∀ i, 0 < x i) :
    (separate h C (record P C x)).1 = clip C (valuationOf U x) := by
  refine Prod.ext rfl ?_
  funext i
  change decide (Lio (x i) < 0) = decide (((-1 : ℤ) ^ (x i).primeFactorsList.length) < 0)
  have he : Lio (x i) < 0 ↔ ((-1 : ℤ) ^ (x i).primeFactorsList.length) < 0 := by
    rw [Lio, ArithmeticFunction.liouville_apply (hx i).ne', ArithmeticFunction.cardFactors_apply]
    exact Int.cast_lt_zero
  exact decide_eq_decide.mpr he

theorem uncapped_model_atom {y : Valuations ι U} (hy : belowCap C y) (k : U → Kind) :
    push univ liftCap (jointLaw (C := C) k (fun _ => True)) y = exponentLaw k y := by
  simp only [push, lift_iff hy, Fintype.sum_ite_eq', jointLaw, independent, exponentLaw,
    phaseLaw, ite_true, tilt_clip hy]
  rfl

theorem uncapped_integer_atom (h : ∀ i, U ⊆ P i)
    {y : Valuations ι U} (hy : belowCap C y) (v : (ι → ℕ) → ℝ) :
    push (box a b) (fun x => liftCap (separate h C (record P C x)).1) v y =
    push (box a b) (valuationOf U) v y := by
  refine sum_congr rfl fun x hx => ?_
  have hp : ∀ i, 0 < x i := fun i => (Nat.zero_le _).trans_lt
    (mem_Ioc.mp (Fintype.mem_piFinset.mp hx i)).1
  by_cases ht : valuationOf U x = y <;> simp [clipped_record h x hp, lift_clip_iff hy, ht]

/-- Raw data for the single-coordinate sieve, weighted projection, and Euler truncation.
The error is calculated from these data and is independent of the observed atoms. -/
structure LocalInput (a b : ι → ℕ) (U : Finset ℕ) (C : ℕ)
    (k : U → Kind) (v : (ι → ℕ) → ℝ) where
  P : ι → Finset ℕ
  primes : ∀ i, ∀ p ∈ P i, Nat.Prime p
  ordered : ∀ i, a i ≤ b i
  positive : 0 < C
  coord : ∀ i, CoordinateData (P i) (a i) (b i) C
  covers : ∀ i, U ⊆ P i
  keep : U → Prop
  allShift : ∀ p, k p = .shift → keep p
  M : ℝ
  E : ℝ
  nonneg : 0 ≤ M
  weight : ∀ z : Evidence ι U C, |partialWeight k keep z| ≤ M
  truncation : ∑ x ∈ box a b, |v x - modelWeight covers k keep (record P C x)| ≤ E

namespace LocalInput

variable (d : LocalInput a b U C k v)

def basicCost : ℝ := d.E + d.M * boxError a b (fun i => (d.coord i).error)

def massCost (S : ℝ) : ℝ :=
  d.basicCost + volume a b * |partialSeries k d.keep (Fintype.card ι) - S|

def atomCost (S : ℝ) : ℝ :=
  d.basicCost + volume a b *
    (partialSeries k d.keep (Fintype.card ι) * tiltCost d.keep (Fintype.card ι) +
      |partialSeries k d.keep (Fintype.card ι) - S|)

variable [Nonempty ι]

theorem mass (S : ℝ) :
    |(∑ x ∈ box a b, v x) - volume a b * S| ≤ d.massCost S :=
  plain_model d.primes d.ordered d.positive d.coord d.covers k d.keep S v
    d.nonneg d.weight d.truncation

theorem atoms (S : ℝ) (A : Finset (Valuations ι U)) (hA : ∀ y ∈ A, belowCap C y) :
    (∑ y ∈ A, |push (box a b) (valuationOf U) v y - volume a b * S * exponentLaw k y|) ≤
      d.atomCost S := by
  have ht := small_model d.primes d.ordered d.positive d.coord d.covers k d.keep d.allShift
    S A liftCap v d.nonneg d.weight d.truncation
  refine le_trans (le_of_eq ?_) ht
  apply sum_congr rfl
  intro y hy
  rw [uncapped_integer_atom d.covers (hA y hy), uncapped_model_atom (hA y hy)]

end LocalInput

end BeyondBox.LocalTitchmarsh

end

/-!
# Cap independence of the error and the integer model
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

variable {ι : Type*} {U : Finset ℕ} {k : U → Kind} {a b : ι → ℕ} {v : (ι → ℕ) → ℝ}
    {C D : ℕ}

theorem clip_zero (hc : 0 < C) (y : Valuations ι U) (p : U) :
    (clip C y).1 p = 0 ↔ y.1 p = 0 := by
  constructor
  · intro h
    funext i
    have he : min (y.1 p i) C = 0 := congrArg Fin.val (congrFun h i)
    change y.1 p i = 0
    omega
  · intro h
    funext i
    apply Fin.ext
    change min (y.1 p i) C = 0
    simp [h]

theorem clipped_weights (hc : 0 < C) (hd : 0 < D)
    (y : Valuations ι U) (keep : U → Prop) :
    partialWeight k keep (clip C y) = partialWeight k keep (clip D y) := by
  apply prod_congr rfl
  intro p _
  simp only [weight_binary, clip_zero hc, clip_zero hd]

namespace LocalInput

variable [Fintype ι] (d : LocalInput a b U C k v)

/-- The cap is a computational device. Raising it changes neither the integer
weight nor the explicit cost of the sieve. -/
def enlarge (h : C ≤ D) : LocalInput a b U D k v where
  P := d.P
  primes := d.primes
  ordered := d.ordered
  positive := d.positive.trans_le h
  coord i := { d.coord i with
    cap := (d.coord i).cap.trans_le (Nat.pow_le_pow_right (by decide) h)
    bcap := (d.coord i).bcap.trans h }
  covers := d.covers
  keep := d.keep
  allShift := d.allShift
  M := d.M
  E := d.E
  nonneg := d.nonneg
  weight := by
    intro z
    have ht := clipped_weights (k := k) d.positive (d.positive.trans_le h) (liftCap z) d.keep
    rw [clip_lift] at ht
    rw [← ht]
    exact d.weight _
  truncation := by
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) d.truncation
    have hp : ∀ i, 0 < x i := fun i => (Nat.zero_le _).trans_lt
      (mem_Ioc.mp (Fintype.mem_piFinset.mp hx i)).1
    simp only [modelWeight, clipped_record d.covers x hp,
      clipped_weights (k := k) d.positive (d.positive.trans_le h)]

theorem all_atoms [Nonempty ι] (S : ℝ) (A : Finset (Valuations ι U)) :
    (∑ y ∈ A, |push (box a b) (valuationOf U) v y - volume a b * S * exponentLaw k y|) ≤
      d.atomCost S := by
  obtain ⟨D, hd, ha⟩ := cap_exists A C
  exact (d.enlarge hd.le).atoms S A ha

theorem massCost_le [Nonempty ι] (S : ℝ) : d.massCost S ≤ d.atomCost S := by
  have hp : ∀ p ∈ U, Nat.Prime p := fun p h => d.primes (Classical.arbitrary ι) p (d.covers _ h)
  have ht : 0 ≤ tiltCost d.keep (Fintype.card ι) := by
    unfold tiltCost
    exact sum_nonneg fun p _ => by split <;> positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (partialSeries_pos hp k d.keep _).le ht)) (volume_nonneg d.ordered))

end LocalInput

end BeyondBox.LocalTitchmarsh
