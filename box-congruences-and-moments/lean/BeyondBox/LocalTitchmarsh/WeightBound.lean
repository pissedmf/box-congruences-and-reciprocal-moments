module

public import BeyondBox.SiftTuples.Factors
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt
public import BeyondBox.MarkedComparison.EulerLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# An elementary square-root estimate for the small Euler product
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

/-- The factor at zero pays for p = 2. Every other slot pays for one odd prime. -/
def oddRatio (i : ℕ) : ℝ :=
  if i = 0 then 4 else (2 * i + 1 : ℝ) / (2 * i - 1 : ℝ)

theorem oddRatio_one (i : ℕ) : 1 ≤ oddRatio i := by
  unfold oddRatio
  split
  · norm_num
  next hi =>
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    rw [le_div_iff₀ (by linarith)]
    linarith

theorem oddRatio_prod (w : ℕ) :
    ∏ i ∈ range (w + 1), oddRatio i = 4 * (2 * w + 1 : ℝ) := by
  induction w with
  | zero => norm_num [oddRatio]
  | succ w ih =>
    rw [prod_range_succ, ih, oddRatio, ite_eq_right (Nat.succ_ne_zero w)]
    push_cast
    rw [show 2 * ((w:ℝ) + 1) - 1 = 2 * w + 1 by ring]
    field_simp

def oddSlot (p : ℕ) : ℕ := if p = 2 then 0 else p / 2

theorem goodWeight_square {p : ℕ} (hp : p.Prime) :
    goodWeight p ^ 2 ≤ oddRatio (oddSlot p) := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · norm_num [goodWeight, oddSlot, oddRatio]
  have h₂ := hp.two_le
  have h₃ : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have he : 2 * ((p / 2 : ℕ) : ℝ) + 1 = p := by
    exact_mod_cast (show 2 * (p / 2) + 1 = p by omega)
  rw [oddSlot, ite_eq_right (show p ≠ 2 by omega), oddRatio,
    ite_eq_right (show p / 2 ≠ 0 by omega), he,
    show 2 * ((p / 2 : ℕ) : ℝ) - 1 = (p:ℝ) - 2 by linarith, goodWeight]
  have h₁ : 0 < (p:ℝ) - 1 := by linarith
  have h₀ : 0 < (p:ℝ) - 2 := by linarith
  field_simp
  nlinarith

/-- This weaker substitute for Mertens already suffices to control the overlap term. -/
theorem small_product {w : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    (hw : ∀ p ∈ S, p ≤ w) :
    ∏ p ∈ S, goodWeight p ≤ 2 * √(2 * w + 1 : ℝ) := by
  have hi : Set.InjOn oddSlot S := by
    intro p h₁ q h₂ he
    have ha := (hp p h₁).eq_two_or_odd
    have hb := (hp q h₂).eq_two_or_odd
    have hc := (hp p h₁).two_le
    have hd := (hp q h₂).two_le
    unfold oddSlot at he
    split_ifs at he <;> omega
  have ht : S.image oddSlot ⊆ range (w + 1) := by
    intro i hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    have h := hw p hp
    rw [mem_range, oddSlot]
    split <;> omega
  have hs := prod_le_prod_of_injOn₀ oddSlot hi ht (fun p hm => goodWeight_square (hp p hm))
    (fun p _ => sq_nonneg _) (fun i _ _ => oddRatio_one i)
  rw [prod_pow, oddRatio_prod] at hs
  have he : (2 * √(2 * w + 1 : ℝ)) ^ 2 = 4 * (2 * w + 1 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  exact le_of_sq_le_sq (hs.trans_eq he.symm) (by positivity)

end BeyondBox.LocalTitchmarsh

end

/-!
# Controlling overlap without a prime number theorem for the Euler factors
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.MarkedComparison Real Filter

theorem weight_nonneg (s : ℤ) (n : ℕ) : 0 ≤ integerWeight s n :=
  le_ciInf fun _ => (model_mem small_prime s n).1

theorem weight_prefix_bound {s : ℤ} {n w : ℕ} (hn : 0 < n * s.natAbs) (hw : 1 ≤ w)
    (he : displacement w (n * s.natAbs) ≤ 1/2) :
    integerWeight s n ≤ 4 * √(2 * w + 1 : ℝ) := by
  have hu : integerWeight s n ≤ model (small (n * s.natAbs + w)) s n :=
    ciInf_le ⟨0, fun _ ⟨_, hz⟩ => hz ▸ (model_mem small_prime s n).1⟩ w
  have hle : w ≤ n * s.natAbs + w := Nat.le_add_left _ _
  have hg := product_close (fun p => localWeight p (n * s.natAbs))
    ((tail_sum hw hle hn).trans he)
  have hb : ∏ p ∈ small (n * s.natAbs + w) \ small w, localWeight p (n * s.natAbs) ≤ 2 := by
    linarith only [(abs_le.mp hg).2, tail_sum hw hle hn, he]
  rw [split_model hle] at hu
  have hm := model_mem (S := small w) small_prime s n
  have hc : cramer (small w) ≤ 2 * √(2 * w + 1 : ℝ) :=
    small_product small_prime (fun _ h => (small_mem.mp h).2)
  refine hu.trans ((mul_le_mul_of_nonneg_left hb hm.1).trans ?_)
  linarith only [hm.2, hc]

/-- It suffices to have log(N|s|) ≤ A L with L ≥ 1. -/
def overlapConstant (A : ℝ) : ℝ := 8 * √(4 * A / log 2 + 11)

theorem weight_sqrt {s : ℤ} {n : ℕ} {L A : ℝ} (hn : 0 < n * s.natAbs)
    (hL : 1 ≤ L) (ha : 0 ≤ A) (hlog : log ((n * s.natAbs : ℕ) : ℝ) ≤ A * L) :
    integerWeight s n ≤ 4 * √(4 * A / log 2 + 11) * √L := by
  let t := log ((n * s.natAbs : ℕ) : ℝ) / log 2 + 2
  let w := ⌈2 * t⌉₊
  have hp : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 < t := add_pos_of_nonneg_of_pos
    (div_nonneg (log_natCast_nonneg _) hp.le) (by norm_num)
  have hw : 1 ≤ w := Nat.one_le_ceil_iff.mpr (by positivity)
  have hwp : (0:ℝ) < w := by exact_mod_cast (show 0 < w from hw)
  have he : displacement w (n * s.natAbs) ≤ 1 / 2 := by
    rw [displacement, ← div_eq_mul_inv, div_le_div_iff₀ hwp (by norm_num)]
    exact le_trans (le_of_eq (by dsimp [t]; ring : _ = 2 * t))
      ((Nat.le_ceil _).trans_eq (one_mul _).symm)
  have hbound : (2 * w + 1 : ℝ) ≤ (4 * A / log 2 + 11) * L := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2 * t by positivity)
    dsimp only [t] at hh
    unfold w t
    rw [add_mul, div_mul_eq_mul_div]
    linarith only [hh, hL, div_le_div_of_nonneg_right hlog hp.le,
      show 4 * A * L / log 2 = 4 * (A * L / log 2) by ring]
  refine (weight_prefix_bound hn hw he).trans ?_
  rw [mul_assoc, ← sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hbound) (by positivity)

theorem overlap_ratio {s : ℤ} {n : ℕ} {L A z : ℝ} (hn : 0 < n * s.natAbs)
    (hL : 1 ≤ L) (ha : 0 ≤ A) (hlog : log ((n * s.natAbs : ℕ) : ℝ) ≤ A * L)
    (hz : overlapConstant A * L ^ (-(1:ℝ)/2) ≤ z)
    {m : ℝ} (hm : L / 2 ≤ m) :
    integerWeight s n ≤ z * m := by
  have hp := zero_lt_one.trans_le hL
  refine (weight_sqrt hn hL ha hlog).trans ?_
  calc
    _ = (overlapConstant A * L ^ (-(1:ℝ)/2)) * (L / 2) := by
      unfold overlapConstant
      rw [show √L = L ^ (-(1:ℝ)/2 + 1) by rw [sqrt_eq_rpow]; norm_num, rpow_add hp, rpow_one]
      ring
    _ ≤ z * m := mul_le_mul hz hm (by positivity)
      ((by unfold overlapConstant; positivity : 0 ≤ overlapConstant A * L ^ (-(1:ℝ)/2)).trans hz)

theorem overlap_eventually (A : ℝ) {η : ℝ} (hη : η < 2) :
    ∀ᶠ L : ℝ in atTop, overlapConstant A * L ^ (-(1:ℝ)/2) ≤ L ^ (-η / 4) := by
  have hp : 0 < -η / 4 + 1/2 := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hp).eventually_ge_atTop (overlapConstant A)] with L hL ht
  refine (mul_le_mul_of_nonneg_right ht (rpow_nonneg hL.le (-(1:ℝ)/2))).trans_eq ?_
  rw [← rpow_add hL, show -η / 4 + 1/2 + -(1:ℝ)/2 = -η / 4 by ring]

end BeyondBox.LocalTitchmarsh
