module

public import BeyondBox.SiftTuples.Mertens
public import BeyondBox.SiftTuples.Affine
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Prime bands defined by their exact logarithmic endpoints
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Real

def logPrimes (t : ℝ) : Finset ℕ := (range (⌊exp t⌋₊ + 1)).filter Nat.Prime

def band (j : ℕ) := logPrimes ((2:ℝ)^(j+1)) \ logPrimes ((2:ℝ)^j)

theorem logPrimes_mem {p : ℕ} {t : ℝ} :
    p ∈ logPrimes t ↔ p.Prime ∧ log p ≤ t := by
  simp only [logPrimes, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (exp_pos t).le]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨hp, (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ)<p)).mpr h⟩
  · rintro ⟨hp,h⟩
    exact ⟨(Real.log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ)<p)).mp h, hp⟩

theorem logPrimes_mono {s t : ℝ} (h : s ≤ t) : logPrimes s ⊆ logPrimes t := by
  intro p hp
  obtain ⟨h₀,h₁⟩ := logPrimes_mem.mp hp
  exact logPrimes_mem.mpr ⟨h₀,h₁.trans h⟩

theorem band_mem {p j : ℕ} :
    p ∈ band j ↔ p.Prime ∧ (2:ℝ)^j < log p ∧ log p ≤ (2:ℝ)^(j+1) := by
  rw [band, mem_sdiff, logPrimes_mem, logPrimes_mem]
  constructor
  · rintro ⟨⟨hp,h⟩,h'⟩
    exact ⟨hp,lt_of_not_ge (fun h₀ => h' ⟨hp,h₀⟩),h⟩
  · rintro ⟨hp,h,h'⟩
    exact ⟨⟨hp,h'⟩,fun h₀ => h.not_ge h₀.2⟩

open scoped Function

theorem disjoint_bands : Pairwise (Disjoint on band) := by
  have hl {i j : ℕ} (h : i < j) : Disjoint (band i) (band j) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have hi := (band_mem.mp hp).2.2
    have hj := (band_mem.mp hq).2.1
    exact hj.not_ge (hi.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h))
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim hl (fun h => (hl h).symm)

private theorem half_sum (S : Finset ℕ) : ∑ j ∈ S, (1/2:ℝ)^j ≤ 2 := by
  have hh (N : ℕ) : (∑ j ∈ range N, (1/2:ℝ)^j) + 2 * (1/2:ℝ)^N = 2 := by
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; linarith
  let m := S.sup id + 1
  have hs : S ⊆ range m := fun j h => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) h))
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans <|
    (le_add_of_nonneg_right (by positivity)).trans_eq (hh m)

theorem dyadic_tail {E T : ℝ} (he : 0 ≤ E) (ht : 0 < T) (S : Finset ℕ)
    (hs : ∀ j ∈ S, T ≤ (2:ℝ)^j) :
    (∑ j ∈ S, E / (2:ℝ)^j) ≤ 2 * E / T := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]; positivity
  let n := S.min' h
  have hn : ∀ j ∈ S, n ≤ j := fun _ hj => min'_le _ _ hj
  have hne : Set.InjOn (fun j => j-n) (S : Set ℕ) := by
    intro i hi j hj hx
    have h₀ := hn _ hi
    have h₁ := hn _ hj
    change i - n = j - n at hx
    omega
  have hu := half_sum (S.image fun j => j-n)
  rw [sum_image hne] at hu
  have hT := hs n (min'_mem _ h)
  calc
    _ = (E / (2:ℝ)^n) * ∑ j ∈ S, (1/2:ℝ)^(j-n) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_of_le (hn _ hj)]
    _ ≤ (E/T) * 2 := mul_le_mul (div_le_div_of_nonneg_left he ht hT) hu
      (by positivity) (by positivity)
    _ = _ := by ring

/-- A published Mertens estimate is required only at the endpoints of
the bands. In this statement its argument is the logarithm of the cutoff. -/
def MertensInput (C R T : ℝ) : Prop :=
  ∀ t : ℝ, T ≤ t → MertensAt (logPrimes t) C R t

def bandRate (C R : ℝ) (j : ℕ) : ℝ := (3 * R / C) / (2:ℝ)^j

theorem band_rate {T C R : ℝ} (ht : 0 < T) (hC : 0 < C) (hR : 0 ≤ R)
    (hr : R/T ≤ C/2) (hm : MertensInput C R T) {j : ℕ} (hj : T ≤ (2:ℝ)^j) :
    |2 * density (band j) - 1| ≤ bandRate C R j := by
  have h₀ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ j)
  have hq := hm _ (hj.trans h₀)
  rw [pow_succ'] at hq
  rw [density, band, pow_succ']
  exact dyadic_mertens (logPrimes_mono (by linarith [ht.trans_le hj]))
    hC (ht.trans_le hj) ((div_le_div_of_nonneg_left hR ht hj).trans hr) (hm _ hj) hq

theorem band_rates_sum {T C R : ℝ} (ht : 0 < T) (hC : 0 < C) (hR : 0 ≤ R)
    (S : Finset ℕ) (hs : ∀ j ∈ S, T ≤ (2:ℝ)^j) :
    (∑ j ∈ S, bandRate C R j) ≤ 2 * (3 * R / C) / T :=
  dyadic_tail (by positivity) ht S hs

end BeyondBox.SiftTuples
