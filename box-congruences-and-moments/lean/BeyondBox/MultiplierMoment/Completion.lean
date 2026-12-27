module

public import BeyondBox.MultiplierMoment.Partitions
public import BeyondBox.MultiplierMoment.Spikes
public import BeyondBox.MultiplierMoment.Collision
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Double completion for primitive characters
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs BeyondBox.Pairs.Targets
open DirichletCharacter
open scoped ComplexConjugate

variable {f i K B : ℕ} [NeZero f] {T : ℝ} {I J L : Finset ℤ}

def wave (f : ℕ) [NeZero f] (I : Finset ℤ) (i : ℕ) : ℂ :=
  ∑ u ∈ I, char ((i : ZMod f) * (u : ZMod f))

theorem wave_trivial (f : ℕ) [NeZero f] (I : Finset ℤ) (i : ℕ) :
    ‖wave f I i‖ ≤ I.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [unit]

theorem wave_norm (hI : Interval I) (i : ℕ) :
    ‖wave f I i‖ = ‖progression (i : ZMod f) I.card‖ := by
  obtain ⟨x, y, hxy, rfl⟩ := hI
  let e := (Ioc x y).card
  have he : (e : ℤ) = y - x := by
    unfold e
    rw [Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.mpr hxy)]
  have hh : wave f (Ioc x y) i = char ((i : ZMod f) * (x : ZMod f)) * progression (i : ZMod f) e := by
    rw [wave, progression, mul_sum]
    symm
    refine sum_bij (fun n _ => x + (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      have := mem_Icc.mp hn
      exact mem_Ioc.mpr (by omega)
    · intro n _ m _ h
      omega
    · intro u hu
      have := mem_Ioc.mp hu
      exact ⟨(u - x).toNat, mem_Icc.mpr (by omega), by omega⟩
    intro n _
    rw [← addition, Int.cast_add, Int.cast_natCast, mul_add]
  rw [hh, norm_mul, unit, one_mul]

/-- Fourier completion here uses the Gauss sum of the inverse character. -/
theorem complete_one (hf : 1 < f) {χ : DirichletCharacter ℂ f} (hχ : χ.IsPrimitive)
    (I : Finset ℤ) :
    (∑ i ∈ Ico 1 f, conj (χ (i : ZMod f)) * wave f I i) =
      S χ I * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hh (u : ℤ) : (∑ i ∈ Ico 1 f,
      conj (χ (i : ZMod f)) * char ((i : ZMod f) * (u : ZMod f))) =
      χ (u : ZMod f) * gaussSum χ⁻¹ ZMod.stdAddChar := by
    have he := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (u : ZMod f)
    rw [inv_inv, gaussSum, ← range_zmod, ← sum_range_add_sum_Ico _ (show 1 ≤ f by omega),
      sum_range_one, Nat.cast_zero, map_zero' _ hf.ne', zero_mul, zero_add] at he
    refine Eq.trans ?_ he
    refine sum_congr rfl fun i _ => ?_
    rw [starRingEnd_apply, MulChar.star_apply', AddChar.mulShift_apply, char, mul_comm (i : ZMod f)]
  simp only [wave, mul_sum, S, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => hh u

def coeff (f : ℕ) [NeZero f] (I J : Finset ℤ) (x : Index) :=
  wave f I x.1 * wave f J x.2.1

theorem complete_pair (hf : 1 < f) {χ : DirichletCharacter ℂ f} (hχ : χ.IsPrimitive)
    (I J L : Finset ℤ) :
    ‖∑ x ∈ spikes f L, conj (χ (residue f x)) * coeff f I J x‖ ^ 2 =
      (f : ℝ) ^ 2 * ‖S χ I * S χ J * conj (S χ L)‖ ^ 2 := by
  have hh : (∑ x ∈ spikes f L, conj (χ (residue f x)) * coeff f I J x) =
      (∑ i ∈ Ico 1 f, conj (χ (i : ZMod f)) * wave f I i) *
      (∑ j ∈ Ico 1 f, conj (χ (j : ZMod f)) * wave f J j) * conj (S χ L) := by
    rw [spikes, sum_product, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_product, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [S, map_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [coeff, residue, map_mul]
    ring
  rw [hh, complete_one hf hχ, complete_one hf hχ]
  have hg : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 = (f : ℝ) := by
    rw [norm_gaussSum_stdAddChar hχ.inv, Real.sq_sqrt (Nat.cast_nonneg f)]
  simp only [norm_mul, mul_pow, hg]
  ring

private theorem energy (hI : Interval I) (ht : height f ≤ T) :
    (∑ i ∈ Ico 1 f, ‖wave f I i‖ ^ 2) ≤ 2 * (f : ℝ) * I.card * T ∧
    (∑ i ∈ Ico 1 f, (short f i : ℝ) * ‖wave f I i‖ ^ 2) ≤ 4 * (f : ℝ) ^ 2 * T := by
  have hh := (harmonic_short (NeZero.pos f)).trans ht
  have h1 (i) (hi : i ∈ Ico 1 f) : ‖wave f I i‖ ≤ 2 * ((f : ℝ) / short f i) := by
    rw [wave_norm hI]
    exact short_geom hi _
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * (f : ℝ) * I.card))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sq]
    exact (mul_le_mul (wave_trivial f I i) (h1 i hi) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4 * (f : ℝ) ^ 2))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hp : 0 < (short f i : ℝ) := Nat.cast_pos.mpr (short_pos hi)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h1 i hi) 2) hp.le).trans_eq
    (by field_simp; ring)

theorem column_energy (hI : Interval I) (hJ : Interval J) (hL : L ⊆ initial K)
    (ht : height f ≤ T) :
    (∑ x ∈ spikes f L, price f (size f x) * ‖coeff f I J x‖ ^ 2) ≤
      16 * (f : ℝ) ^ 2 * T ^ 2 *
        ((I.card : ℝ) * J.card * K + f * (K : ℝ) ^ 2) := by
  let U (i : ℕ) := ‖wave f I i‖ ^ 2
  let V (j : ℕ) := ‖wave f J j‖ ^ 2
  let A (i : ℕ) := (short f i : ℝ) * U i
  let C (j : ℕ) := (short f j : ℝ) * V j
  let Y := Ico 1 f
  have hh : (∑ x ∈ spikes f L, price f (size f x) * ‖coeff f I J x‖ ^ 2) =
      (∑ i ∈ Y, U i) * (∑ j ∈ Y, V j) * L.card +
      (∑ i ∈ Y, A i) * (∑ j ∈ Y, C j) * (∑ r ∈ L, (r.toNat : ℝ)) / f := by
    rw [spikes, sum_product]
    have he (i j : ℕ) (r : ℤ) :
        price f (size f (i,j,r)) * ‖coeff f I J (i,j,r)‖ ^ 2 =
          U i * V j + A i * C j * r.toNat / f := by
      simp only [price, size, coeff, U, V, A, C, norm_mul, mul_pow, Nat.cast_mul]
      ring
    simp only [sum_product, he, sum_add_distrib]
    congr 1
    · simp only [sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul, Y]
      ring
    simp only [← sum_div, ← mul_sum, ← sum_mul, Y]
  have hv : 0 ≤ ∑ i ∈ Y, V i := sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ ∑ i ∈ Y, C i := sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)
  have ht' := (hp f).trans ht
  have hk : L.card ≤ K := (card_le_card hL).trans_eq (card_initial K)
  have hr : (∑ r ∈ L, (r.toNat : ℝ)) ≤ (K : ℝ)^2 := by
    refine (sum_le_sum (g := fun _ => (K : ℝ)) (fun r h =>
      Nat.cast_le.mpr (show r.toNat ≤ K from by have := mem_initial.mp (hL h); omega))).trans ?_
    rw [sum_const, nsmul_eq_mul, sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)
  have hi := energy hI ht
  have hj := energy hJ ht
  rw [hh]
  refine (add_le_add (mul_le_mul (mul_le_mul hi.1 hj.1 hv (by positivity))
      (Nat.cast_le.mpr hk) (by positivity) (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hi.2 hj.2 hc (by positivity)) hr
      (sum_nonneg fun _ _ => by positivity) (by positivity)) (Nat.cast_nonneg f))).trans ?_
  have hf := NeZero.pos f
  field_simp
  nlinarith [show (0 : ℝ) ≤ (I.card : ℝ) * J.card * K by positivity]

/-- The two-frequency estimate in C04, with explicit losses. -/
theorem dual (hT : Cost B T) (hf : 1 < f) (hfB : f ≤ B) (hb : f * f * K < B)
    (hI : Interval I) (hJ : Interval J) (hL : L ⊆ initial K) :
    (∑ χ : DirichletCharacter ℂ f with χ.IsPrimitive,
        ‖S χ I * S χ J * conj (S χ L)‖ ^ 2) ≤
      128 * T ^ 5 * f.totient * ((I.card : ℝ) * J.card * K + f * (K : ℝ) ^ 2) := by
  have ht := hT.pos
  have hf' := NeZero.pos f
  have hm := compressed_moment (spikes f L) (residue f) (coeff f I J) (fun x => price f (size f x))
    (fun _ _ => price_pos _ _) (by positivity : 0 ≤ 8 * T ^ 3) (fun z _ => product_row hT hb hL z)
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < (f : ℝ)^2), mul_sum]
  refine le_trans ?_ (le_trans hm ?_)
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive) univ)
      (fun _ _ _ => sq_nonneg _))
    exact (sum_congr rfl fun _ h => (complete_pair hf (mem_filter.mp h).2 I J L).symm).le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (column_energy hI hJ hL (hT.harm f hfB)) (by positivity)) (Nat.cast_nonneg _)).trans_eq (by ring)

end BeyondBox.MultiplierMoment
