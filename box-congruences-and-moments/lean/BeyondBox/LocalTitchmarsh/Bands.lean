module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp

/-!
# Fair-coin failure probabilities and their exact logarithmic order
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Real

/-- The binomial numerator for fewer than K occupied bands. -/
def choices (K n : ℕ) : ℝ := ∑ d ∈ range K, (n.choose d : ℝ)

theorem choices_nonneg (K n : ℕ) : 0 ≤ choices K n :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem choices_bounds {K n : ℕ} {c C y : ℝ} (hK : 0 < K) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (hC : 1 ≤ C * y)
    (hl : c * y + K ≤ n) (hu : (n : ℝ) ≤ C * y) :
    (c ^ (K - 1) / ((K - 1).factorial : ℝ)) * y ^ (K - 1) ≤ choices K n ∧
    choices K n ≤ (K * C ^ (K - 1)) * y ^ (K - 1) := by
  constructor
  · have hkn : K ≤ n := by
      exact_mod_cast (show (K : ℝ) ≤ n by linarith [mul_nonneg hc hy])
    have hb : c * y ≤ (↑(n + 1 - (K - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      linarith
    calc
      _ = (c * y) ^ (K - 1) / ((K - 1).factorial : ℝ) := by
        rw [mul_pow, div_mul_eq_mul_div]
      _ ≤ ((↑(n + 1 - (K - 1) : ℕ) : ℝ) ^ (K - 1)) / ((K - 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc hy) hb _) (Nat.cast_nonneg _)
      _ ≤ (n.choose (K - 1) : ℝ) := Nat.pow_le_choose (K - 1) n
      _ ≤ _ := single_le_sum (f := fun d => (n.choose d : ℝ))
        (fun d _ => Nat.cast_nonneg _) (mem_range.mpr (by omega))
  · have h (d : ℕ) (hd : d ∈ range K) : (n.choose d : ℝ) ≤ (C * y) ^ (K - 1) := by
      have hd' := mem_range.mp hd
      calc
        _ ≤ (n : ℝ) ^ d := by exact_mod_cast Nat.choose_le_pow n d
        _ ≤ (C * y) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hu d
        _ ≤ _ := pow_le_pow_right₀ hC (by omega)
    refine (sum_le_sum h).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_pow, mul_assoc]

theorem geometric_bounds {n : ℕ} {L τ D : ℝ} (hL : 0 < L)
    (hn : |(n : ℝ) * log 2 - τ * log L| ≤ D) :
    exp (-D) * L ^ (-τ) ≤ (1 / 2 : ℝ) ^ n ∧ (1 / 2 : ℝ) ^ n ≤ exp D * L ^ (-τ) := by
  have ht : (1 / 2 : ℝ) ^ n = exp (-((n : ℝ) * log 2)) := by
    rw [exp_neg, exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]
  rw [ht, rpow_def_of_pos hL, ← exp_add, ← exp_add, exp_le_exp, exp_le_exp]
  rw [abs_le] at hn
  constructor <;> linarith

variable {ι : Type*} [Fintype ι]

/-- Four residue lists in each of the labelled coordinates. -/
def failureRate (K : ℕ) (J : ι → Fin 4 → ℕ) : ℝ :=
  ∏ i, ∏ r, (1 / 2 : ℝ) ^ (J i r) * choices K (J i r)

theorem failureRate_split (K : ℕ) (J : ι → Fin 4 → ℕ) :
    failureRate K J =
      (1 / 2 : ℝ) ^ (∑ i, ∑ r, J i r) * (∏ i, ∏ r, choices K (J i r)) := by
  simp only [failureRate, prod_mul_distrib, prod_pow_eq_pow_sum]

theorem choices_product {K : ℕ} {J : ι → Fin 4 → ℕ} {c C y : ℝ}
    (hK : 0 < K) (hy : 0 ≤ y) (hc : 0 ≤ c) (hC : 1 ≤ C * y)
    (hl : ∀ i r, c * y + K ≤ J i r) (hu : ∀ i r, (J i r : ℝ) ≤ C * y) :
    (c ^ (K - 1) / ((K - 1).factorial : ℝ)) ^ (4 * Fintype.card ι) *
      y ^ ((K - 1) * (4 * Fintype.card ι)) ≤ (∏ i, ∏ r, choices K (J i r)) ∧
    (∏ i, ∏ r, choices K (J i r)) ≤ (K * C ^ (K - 1)) ^ (4 * Fintype.card ι) *
      y ^ ((K - 1) * (4 * Fintype.card ι)) := by
  have he (a : ℝ) : a ^ (4 * Fintype.card ι) * y ^ ((K - 1) * (4 * Fintype.card ι)) =
      ∏ _i : ι, ∏ _r : Fin 4, a * y ^ (K - 1) := by
    simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_pow, Nat.mul_assoc]
  have hb (i : ι) (r : Fin 4) := choices_bounds hK hy hc hC (hl i r) (hu i r)
  rw [he, he]
  constructor
  · exact prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => by positivity)
      fun i _ => prod_le_prod₀ (fun _ _ => by positivity) fun r _ => (hb i r).1
  · exact prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => choices_nonneg _ _)
      fun i _ => prod_le_prod₀ (fun _ _ => choices_nonneg _ _) fun r _ => (hb i r).2

/-- The manuscript has τ = S - kρ - 3kη. The error in the total band length
can be any fixed D. Both constants are independent of L. -/
theorem failureRate_bounds {K : ℕ} {J : ι → Fin 4 → ℕ} {L τ D c C : ℝ}
    (hK : 0 < K) (hL : 1 ≤ L) (hc : 0 ≤ c) (hC : 1 ≤ C * log L)
    (hl : ∀ i r, c * log L + K ≤ J i r) (hu : ∀ i r, (J i r : ℝ) ≤ C * log L)
    (hn : |((∑ i, ∑ r, J i r : ℕ) : ℝ) * log 2 - τ * log L| ≤ D) :
    exp (-D) * L ^ (-τ) *
      ((c ^ (K - 1) / ((K - 1).factorial : ℝ)) ^ (4 * Fintype.card ι) *
        (log L) ^ ((K - 1) * (4 * Fintype.card ι))) ≤ failureRate K J ∧
    failureRate K J ≤ exp D * L ^ (-τ) *
      ((K * C ^ (K - 1)) ^ (4 * Fintype.card ι) *
        (log L) ^ ((K - 1) * (4 * Fintype.card ι))) := by
  have hp := geometric_bounds (zero_lt_one.trans_le hL) hn
  have ht := log_nonneg hL
  have hn' := choices_product hK ht hc hC hl hu
  rw [failureRate_split]
  exact ⟨mul_le_mul hp.1 hn'.1 (by positivity) (by positivity),
    mul_le_mul hp.2 hn'.2 (prod_nonneg fun _ _ => prod_nonneg fun _ _ => choices_nonneg _ _)
      (by positivity)⟩

end BeyondBox.LocalTitchmarsh

end

/-!
# Counting dyadic bands in the four residue classes
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Real

/-- The index j is 4n+r. Each band must be entirely inside the prescribed log range. -/
def bandIndices (lo hi : ℝ) (r : Fin 4) : Finset ℕ :=
  Icc ⌈(lo - r.val) / 4⌉₊ ⌊(hi - 1 - r.val) / 4⌋₊

theorem bandIndex_mem {lo hi : ℝ} (hl : 3 ≤ lo) (hh : lo + 1 ≤ hi) (r : Fin 4) (n : ℕ) :
    n ∈ bandIndices lo hi r ↔ lo ≤ (4 * n + r.val : ℕ) ∧ (4 * n + r.val + 1 : ℕ) ≤ hi := by
  have hr : (r.val : ℝ) ≤ 3 := by exact_mod_cast (show r.val ≤ 3 by omega)
  rw [bandIndices, mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)]
  push_cast
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

theorem bandIndex_card {lo hi : ℝ} (hl : 3 ≤ lo) (hh : lo + 1 ≤ hi) (r : Fin 4) :
    |4 * ((bandIndices lo hi r).card : ℝ) - (hi - lo)| ≤ 5 := by
  have hr : (r.val : ℝ) ≤ 3 := by exact_mod_cast (show r.val ≤ 3 by omega)
  let a := (lo - r.val) / 4
  let b := (hi - 1 - r.val) / 4
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hc : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1 :=
    (Nat.ceil_le_floor_add_one a).trans (Nat.add_le_add_right (Nat.floor_le_floor hab) 1)
  rw [bandIndices, Nat.card_Icc, Nat.cast_sub hc, Nat.cast_add, Nat.cast_one]
  have h1 := Nat.le_ceil a
  have h2 := Nat.ceil_lt_add_one ha
  have h3 := Nat.floor_le (ha.trans hab)
  have h4 := Nat.lt_floor_add_one b
  dsimp [a, b] at h1 h2 h3 h4
  rw [abs_le]
  constructor <;> linarith

def bandSizes (L ρ η α : ℝ) (r : Fin 4) : ℕ :=
  (bandIndices ((ρ + η) * log L / log 2) ((α - 2 * η) * log L / log 2) r).card

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem band_range {L ρ η α : ℝ} (hL : 1 ≤ L) (hρ : 0 ≤ ρ)
    (hα : ρ + 8 * η ≤ α) (hsize : 5 * log 2 ≤ η * log L) (r : Fin 4) (n : ℕ) :
    n ∈ bandIndices ((ρ + η) * log L / log 2) ((α - 2 * η) * log L / log 2) r ↔
      L ^ (ρ + η) ≤ (2 : ℝ) ^ (4 * n + r.val) ∧
        (2 : ℝ) ^ (4 * n + r.val + 1) ≤ L ^ (α - 2 * η) := by
  have h₁ := mul_nonneg hρ (log_nonneg hL)
  have h₂ := mul_le_mul_of_nonneg_right hα (log_nonneg hL)
  have hp := zero_lt_one.trans_le hL
  have ht := log_two_pos
  have hl : 3 ≤ (ρ + η) * log L / log 2 := (le_div_iff₀ ht).mpr (by linarith)
  have hh : (ρ + η) * log L / log 2 + 1 ≤ (α - 2 * η) * log L / log 2 := by
    rw [le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    linarith
  rw [bandIndex_mem hl hh, div_le_iff₀ ht, le_div_iff₀ ht,
    ← log_le_log_iff (rpow_pos_of_pos hp (ρ + η)) (pow_pos (by norm_num : (0 : ℝ) < 2) _),
    ← log_le_log_iff (pow_pos (by norm_num : (0 : ℝ) < 2) _) (rpow_pos_of_pos hp (α - 2 * η)),
    log_rpow hp, log_pow, log_pow, log_rpow hp]

theorem band_error {L ρ η α : ℝ} (hL : 1 ≤ L) (hρ : 0 ≤ ρ)
    (hα : ρ + 8 * η ≤ α) (hsize : 5 * log 2 ≤ η * log L) (r : Fin 4) :
    |4 * (bandSizes L ρ η α r : ℝ) * log 2 - (α - ρ - 3 * η) * log L| ≤ 5 * log 2 := by
  have h₁ := mul_nonneg hρ (log_nonneg hL)
  have h₂ := mul_le_mul_of_nonneg_right hα (log_nonneg hL)
  have ht := log_two_pos
  have hl : 3 ≤ (ρ + η) * log L / log 2 := (le_div_iff₀ ht).mpr (by linarith)
  have hh : (ρ + η) * log L / log 2 + 1 ≤ (α - 2 * η) * log L / log 2 := by
    rw [le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    linarith
  have h := mul_le_mul_of_nonneg_right (bandIndex_card hl hh r) ht.le
  rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht] at h
  simp only [sub_mul, div_mul_cancel₀ _ ht.ne'] at h
  unfold bandSizes
  simp only [sub_mul]
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h]

variable {ι : Type*} [Fintype ι]

/-- Summing over all lists costs a bounded endpoint error for each coordinate. -/
theorem total_band_error {L ρ η : ℝ} (hL : 1 ≤ L) (hρ : 0 ≤ ρ)
    (α : ι → ℝ) (hα : ∀ i, ρ + 8 * η ≤ α i)
    (hsize : 5 * log 2 ≤ η * log L) :
    |((∑ i, ∑ r, bandSizes L ρ η (α i) r : ℕ) : ℝ) * log 2 -
      ((∑ i, α i) - Fintype.card ι * ρ - 3 * Fintype.card ι * η) * log L| ≤
        Fintype.card ι * (5 * log 2) := by
  have h (i : ι) : |(∑ r, (bandSizes L ρ η (α i) r : ℝ)) * log 2 -
      (α i - ρ - 3 * η) * log L| ≤ 5 * log 2 := by
    have hb := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (s := univ) fun r _ => band_error hL hρ (hα i) hsize r)
    simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hb
    rw [abs_le] at hb ⊢
    constructor <;> linarith only [hb]
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => h i)
  simp only [sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at hs
  simp only [Nat.cast_sum]
  rw [abs_le] at hs ⊢
  constructor <;> linarith only [hs]

end BeyondBox.LocalTitchmarsh
