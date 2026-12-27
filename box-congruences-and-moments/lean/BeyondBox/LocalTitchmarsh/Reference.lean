module

public import BeyondBox.LocalTitchmarsh.Rectangles
public import BeyondBox.LocalTitchmarsh.Data
public import BeyondBox.LocalTitchmarsh.EqualSeries
public import BeyondBox.SiftTuples.Vanish

/-!
# Building the local model from one-dimensional sieve data
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι] {s : ℤ} {q : ℕ} {U : Finset ℕ} {J : ι → Segment}

def observed (U : Finset ℕ) (s : ℤ) (q : ℕ) :=
  exponentLaw (ι := ι) (localKinds U q s)

def mainMass (s : ℤ) (q : ℕ) (J : ι → Segment) :=
  realVolume J * series (Fintype.card ι) s.natAbs q

/-- The auxiliary primes may include more than the observation. No error estimate
for a tuple distribution is required here. -/
structure SieveInput (q : ℕ) (s : ℤ) (J : ι → Segment) (U : Finset ℕ) where
  W : Finset ℕ
  P : ι → Finset ℕ
  w : ℕ
  r : ℕ
  C : ℕ
  positive : 0 < q
  shift : 0 < s.natAbs
  admissible : q.Coprime s.natAbs
  initial_set : initial w ⊆ W
  includes : U ⊆ W
  covers : ∀ i, W ⊆ P i
  primes : ∀ i, ∀ p ∈ P i, Nat.Prime p
  large : s.natAbs ≤ w
  q_bound : q < 2^r
  value_bound : q * (∏ i, upper J i) < 2^r
  exponent : 0 < C
  coord : ∀ i, CoordinateData (P i) (lower J i) (upper J i) C
  small_weight : eulerError w r 4 ≤ 1/2
  small_series : eulerError w r (2 * Fintype.card ι) ≤ 1/2

namespace SieveInput

variable [Nonempty ι] (d : SieveInput q s J U)

theorem primes_W : ∀ p ∈ d.W, Nat.Prime p := fun p h =>
  d.primes (Classical.arbitrary ι) p (d.covers _ h)

omit [Nonempty ι] [Fintype ι] in
theorem ordered (J : ι → Segment) : ∀ i, lower J i ≤ upper J i :=
  fun i => (J i).start_le_stop

def localInput : LocalInput (lower J) (upper J) d.W d.C (localKinds d.W q s)
    (modelOnBox q s) where
  P := d.P
  primes := d.primes
  ordered := ordered J
  positive := d.exponent
  coord := d.coord
  covers := d.covers
  keep := cutoff d.w
  allShift := shift_kept q (by have := d.shift; omega) d.large
  M := mertensProduct d.w
  E := volume (lower J) (upper J) * (2 * eulerError d.w d.r 4 * mertensProduct d.w)
  nonneg := (mertensProduct_pos _).le
  weight := partialWeight_bound d.primes_W d.initial_set _
  truncation := box_weight_error d.primes_W d.initial_set d.admissible d.covers (ordered J)
    (fun i => (d.coord i).bcap) (d.shift.trans_le d.large) (by have := d.shift; omega)
    d.large d.positive d.value_bound d.small_weight

/-- The coordinate errors include the Liouville and Brun inputs. The final summand
charges rounding the sides against the outer box. -/
def cost : ℝ :=
  d.localInput.basicCost + volume (lower J) (upper J) *
    (mertensProduct d.w * (8 * (Fintype.card ι : ℝ) / d.w) +
      2 * eulerError d.w d.r (2 * Fintype.card ι) * mertensProduct d.w) +
    |volume (lower J) (upper J) - realVolume J| * |series (Fintype.card ι) s.natAbs q|

theorem atomCost_le :
    d.localInput.atomCost (series (Fintype.card ι) s.natAbs q) +
      |volume (lower J) (upper J) - realVolume J| * |series (Fintype.card ι) s.natAbs q| ≤
      d.cost := by
  have hs : s ≠ 0 := by have := d.shift; omega
  have hw := d.shift.trans_le d.large
  have he := series_error d.primes_W d.initial_set d.admissible hw hs d.large d.positive
    d.q_bound _ d.small_series
  rw [← series_eq d.positive d.shift] at he
  have ht : 0 ≤ tiltCost (U := d.W) (cutoff d.w) (Fintype.card ι) := by
    unfold tiltCost
    exact sum_nonneg fun _ _ => by split <;> positivity
  unfold LocalInput.atomCost cost
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add ?_ he) (volume_nonneg (ordered J)))) le_rfl
  exact mul_le_mul (partialSeries_bound d.primes_W d.initial_set _ _)
    (cutoff_tilt _ _ hw) ht (mertensProduct_pos _).le

end SieveInput

end BeyondBox.LocalTitchmarsh

end

/-!
# Uniform estimates on the reference mass and all its observed atoms
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Q q : ℕ} {s : ℤ} {I : ι → Segment}
    {U : Finset ℕ} {E : ℝ}

/-- The data demanded of the unweighted columns. The bound applies to explicit
coordinate, truncation and rounding costs, including arbitrarily small subboxes. -/
structure Reference (Q : ℕ) (I : ι → Segment) (s : ℤ) (U : Finset ℕ) (E : ℝ) where
  primes : ∀ p ∈ U, Nat.Prime p
  nonneg : 0 ≤ E
  input : ∀ q ∈ Ico Q (2*Q), q.Coprime s.natAbs → ∀ J : Subboxes I, SieveInput q s J.val U
  bound : ∀ q hq hc J, (input q hq hc J).cost ≤ E

namespace Reference

variable (d : Reference Q I s U E)
include d

theorem atoms (hq : q ∈ Ico Q (2*Q)) (J : Subboxes I) (A : Finset (Valuations ι U)) :
    (∑ y ∈ A, |(∑ t : State Q I, if t.val none = q ∧ inside J.val (sides t.val) ∧
      valuationOf U (sides t.val) = y then ν s t else 0) -
        mainMass s q J.val * observed U s q y|) ≤ E := by
  by_cases hc : q.Coprime s.natAbs
  · let e := d.input q hq hc J
    exact (rectangular_atoms (w := modelTuple s) e.includes (ambient_cover hq J)
      d.primes e.localInput A _).trans (e.atomCost_le.trans (d.bound q hq hc J))
  · have hz (t : State Q I) (he : t.val none = q) : ν s t = 0 := by
      change modelOnBox (t.val none) s (sides t.val) = 0
      rw [he]
      exact model_inadmissible hc _
    refine le_trans (le_of_eq (sum_eq_zero fun y _ => ?_)) d.nonneg
    rw [mainMass, series, ite_eq_right hc, mul_zero, zero_mul, sub_zero, abs_eq_zero]
    apply sum_eq_zero
    intro t _
    split
    next h => exact hz t h.1
    next => rfl

theorem mass (hq : q ∈ Ico Q (2*Q)) (J : Subboxes I) :
    |(∑ t : State Q I, if t.val none = q ∧ inside J.val (sides t.val) then ν s t else 0) -
      mainMass s q J.val| ≤ E := by
  by_cases hc : q.Coprime s.natAbs
  · let e := d.input q hq hc J
    exact (rectangular_mass (w := modelTuple s) (ambient_cover hq J)
      e.localInput _).trans ((add_le_add (e.localInput.massCost_le _) le_rfl).trans
        (e.atomCost_le.trans (d.bound q hq hc J)))
  · unfold ν
    rw [sum_at_modulus (ambient_cover hq J)]
    have hz (x : ι → ℕ) : modelTuple s (place q x) = 0 := model_inadmissible hc x
    simpa only [mainMass, series, ite_eq_right hc, mul_zero, hz, sum_const_zero,
      sub_zero, abs_zero] using d.nonneg

theorem total :
    |(∑ t : State Q I, ν s t) - realVolume I * sigmaQ (Fintype.card ι) s.natAbs Q| ≤ Q * E := by
  let J : Subboxes I := ⟨I, fun _ => Set.Subset.rfl⟩
  have h (q) (hq : q ∈ Ico Q (2*Q)) :
      |(∑ x ∈ grid I, modelTuple s (place q x)) - mainMass s q I| ≤ E := by
    have ht := d.mass hq J
    unfold ν at ht
    rwa [sum_at_modulus (ambient_cover hq J)] at ht
  unfold ν sigmaQ
  rw [ambient_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * Q - Q = Q by omega]

end Reference

end BeyondBox.LocalTitchmarsh
