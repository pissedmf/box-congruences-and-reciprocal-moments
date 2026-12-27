module

public import BeyondBox.SiftTuples.Main

/-!
# Uniform sieve errors on all allowed patterns
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

abbrev Lists := Fin 4 ⊕ Fin 4
abbrev Plan := BandPlan ℕ Lists
abbrev Box (ι : Type*) := SieveBox ι ℕ Lists

/-- The endpoints here are logarithms of the primality cutoffs. -/
def primeLimit (L : ℝ) : ℝ := L / (log L)^2

theorem indexed_card {S : Finset ℕ} {L : ℝ} (h : ∀ j ∈ S, (2:ℝ)^(j+1) ≤ L) :
    (2:ℝ)^S.card ≤ max 1 L := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, card_empty, pow_zero]
    exact le_max_left _ _
  have hs : S ⊆ range (S.max' hS + 1) :=
    fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hx))
  have hc := (card_le_card hs).trans (card_range _).le
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc).trans
    ((h _ (max'_mem S hS)).trans (le_max_right _ _))

theorem rounding_fee {S : Finset ℕ} {L : ℝ} (hL : 2 ≤ L)
    (h : ∀ j ∈ S, (2:ℝ)^(j+1) ≤ L) :
    2 * L ^ (-(6:ℝ)) ≤ L⁻¹ * (1/2:ℝ)^S.card := by
  have hp : 0 < L := by linarith
  have hx := indexed_card h
  rw [max_eq_right (by linarith)] at hx
  have hy := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^S.card) hx
  rw [rpow_neg hp.le, show (6:ℝ) = (6:ℕ) by norm_num, rpow_natCast,
    one_div, inv_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hy)
    (by positivity : 0 ≤ L⁻¹))
  field_simp
  have := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 1 ≤ 4)
  simpa only [pow_one] using hL.trans (by simpa using this)

theorem small_prime_count {S : Finset ℕ} {u : ℝ}
    (hu : 1 ≤ u) (hs : S ⊆ logPrimes u) :
    log (1 + 2 * (S.card:ℝ)) ≤ 4 * u := by
  have hc : (S.card:ℝ) ≤ (logPrimes u).card := by exact_mod_cast card_le_card hs
  have hh : 1 + 2 * (S.card:ℝ) ≤ 2 * (1 + ((logPrimes u).card:ℝ)) := by linarith
  refine (log_le_log (by positivity) hh).trans ?_
  rw [log_mul (by norm_num) (by positivity)]
  linarith [logPrimes_card hu, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem sieve_ready {I : SieveInterval} {L u : ℝ} (hL : 2 ≤ L)
    (hu : 1 ≤ u) (huL : u ≤ L)
    (hs : I.band ∪ I.extra ⊆ logPrimes u)
    (hr : reciprocalMass (logPrimes L) ≤ 2 * log L)
    (hj : I.j = sieveOrder L 6) (hp : 0 < I.H)
    (hl : 7 * log L + 4 * sieveOrder L 6 * u ≤ log I.H) :
    I.Ready L 6 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  constructor
  · exact hp
  · have h₁ := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p:ℝ))
      (hs.trans (logPrimes_mono huL)) (fun _ _ _ => by positivity)
    have hsum : (∑ p ∈ I.band ∪ I.extra, 2 / (p:ℝ)) ≤ 2 * (2 * log L) := by
      have he := mul_le_mul_of_nonneg_left (h₁.trans hr) (by norm_num : (0:ℝ) ≤ 2)
      simpa only [mul_sum,mul_one_div] using he
    rw [hj, sieveOrder]
    have hx := (div_le_iff₀ h₂).mp (Nat.le_ceil (((6:ℝ)+8)*log L/log 2))
    linarith
  · rw [hj]
    have hc := mul_le_mul_of_nonneg_left (small_prime_count hu hs)
      (Nat.cast_nonneg (α := ℝ) (sieveOrder L 6))
    linarith [Real.log_le_log (by norm_num) hL]

/-- One-coordinate data before a pattern of occupancy is specified. -/
structure Limits (D : Plan) (L T u : ℝ) : Prop where
  bands : D.B = band
  order : D.j = sieveOrder L 6
  lower : ∀ j ∈ indexedUnion D.L, T ≤ (2:ℝ)^j
  upper : ∀ j ∈ indexedUnion D.L, (2:ℝ)^(j+1) ≤ u
  extras : D.extra ⊆ logPrimes u
  positive : 0 < SieveBox.width D
  scale : 7 * log L + 4 * sieveOrder L 6 * u ≤ log (SieveBox.width D)

theorem accuracy {D : Plan} {L T u c R : ℝ} (K : ℕ) (hL : 2 ≤ L)
    (ht : 0 < T) (hc : 0 < c) (hR : 0 ≤ R) (hr : R/T ≤ c/2)
    (hm : MertensInput c R T) (he : 2 * (3 * R / c) / T ≤ 1/2)
    (hu : 1 ≤ u) (huL : u ≤ L) (h : Limits D L T u)
    (hs : reciprocalMass (logPrimes L) ≤ 2 * log L) : D.Accuracy K L⁻¹ := by
  refine band_accuracy D K h.bands ht hc hR hr hm h.lower he (by linarith : 0 < L) ?_
    (rounding_fee hL (fun j hj => (h.upper j hj).trans huL))
  intro A _
  refine sieve_ready hL hu huL ?_ hs h.order h.positive h.scale
  intro p hp
  rcases mem_union.mp hp with hb | hx
  · obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hb
    rw [h.bands] at hp
    obtain ⟨hpr,_,h₂⟩ := band_mem.mp hp
    have hj₀ : j ∈ indexedUnion D.L := by
      let : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
      exact (mem_sdiff.mp hj).1
    exact logPrimes_mem.mpr ⟨hpr,h₂.trans (h.upper j hj₀)⟩
  · exact h.extras hx

end BeyondBox.TupleBudgets
