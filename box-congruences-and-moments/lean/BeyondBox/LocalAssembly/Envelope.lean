module

public import BeyondBox.LocalAssembly.Domain
public import BeyondBox.LocalTitchmarsh.Weights
public import BeyondBox.MarkedThreshold.Main

/-!
# A dyadic covering valid simultaneously for the shifted product and the sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.MarkedComparison Real Filter

variable {ι : Type*} [Fintype ι] {Q X : ℕ} {I : ι → Segment}
  {M α : ι → ℝ} {D L : ℝ} {s : ℤ}

def factor (k : ℕ) : ℝ := 2 ^ (k + 1)

structure Envelope (k : ℕ) (s : ℤ) (L : ℝ) (X : ℕ) : Prop where
  hs : 0 < s.natAbs
  large : 1 ≤ L
  four : 2 * log 4 ≤ L
  shift : 2 * |(s:ℝ)| ≤ exp L
  shiftLog : log s.natAbs ≤ L
  lower : 4 * factor k * exp L ≤ X
  upper : (X:ℝ) ≤ 5 * factor k * exp L
  logUpper : log X ≤ (6/5) * L

theorem factor_large (k : ℕ) : 1 ≤ factor k := one_le_pow₀ (by norm_num)

theorem envelope_eventually (k : ℕ) (hs : 0 < s.natAbs) :
    ∀ᶠ L : ℝ in atTop, ∃ X, Envelope k s L X := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * log 4),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (2 * |(s:ℝ)|)),
    eventually_ge_atTop (log s.natAbs), eventually_ge_atTop (5 * log (5 * factor k))]
    with L hL h4 hS hsL hc
  have he := exp_pos L
  have hf := factor_large k
  have hg : 1 ≤ factor k * exp L := one_le_mul_of_one_le_of_one_le hf
    (one_le_exp (by linarith))
  let X := ⌈4 * factor k * exp L⌉₊
  have hx : 4 * factor k * exp L ≤ X := Nat.le_ceil _
  have hy : (X:ℝ) ≤ 5 * factor k * exp L := by
    have : (X:ℝ) < 4 * factor k * exp L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨X, hs, hL, h4, hS, hsL, hx, hy, ?_⟩
  have := Real.log_le_log (show 0 < (X:ℝ) by linarith) hy
  rw [log_mul (by positivity) he.ne', log_exp] at this
  linarith

namespace Envelope

variable (e : Envelope (Fintype.card ι) s L X) (h : Sizes Q M α I D)
  (hL : log (scale Q M) = L)

theorem logLower {k : ℕ} (e : Envelope k s L X) : L ≤ log X := by
  have hf := mul_le_mul_of_nonneg_right (factor_large k) (exp_pos L).le
  have ht := Real.log_le_log (exp_pos L)
    (show exp L ≤ (X:ℝ) by linarith [e.lower, exp_pos L])
  simpa only [log_exp] using ht

theorem positive {k : ℕ} (e : Envelope k s L X) : 0 < X := by
  by_contra! hz
  have hx : X = 0 := by omega
  have := e.logLower
  rw [hx, Nat.cast_zero, log_zero] at this
  linarith [e.large]

theorem originLog {k : ℕ} (e : Envelope k s L X) : L/2 ≤ log (exp L / 4) := by
  rw [log_div (exp_pos L).ne' (by norm_num), log_exp]
  linarith [e.four]

include e h hL

omit e in
theorem product_bounds (x : Option ι → ℕ) (hx : x ∈ ambient Q I) :
    exp L ≤ ((∏ i, x i : ℕ) : ℝ) ∧
      ((∏ i, x i : ℕ) : ℝ) ≤ factor (Fintype.card ι) * exp L := by
  rw [← hL, exp_log h.scale_pos]
  exact h.value_bounds ⟨_, hx⟩

omit e h hL in
theorem windowSize :
    exp L / 4 * 2 ^ (Fintype.card ι + 4) = 2 * factor (Fintype.card ι) * exp L := by
  rw [show Fintype.card ι + 4 = (Fintype.card ι + 1) + 3 by omega, pow_add, factor]
  ring

omit e h hL in
theorem largeValue : exp L ≤ factor (Fintype.card ι) * exp L :=
  le_mul_of_one_le_left (exp_pos _).le (factor_large _)

theorem shifted_bounds (x : Option ι → ℕ) (hx : x ∈ ambient Q I) :
    exp L / 4 < (↑(∏ i, x i):ℝ) + s ∧
      (↑(∏ i, x i):ℝ) + s ≤ 2 * factor (Fintype.card ι) * exp L := by
  obtain ⟨hl, hu⟩ := product_bounds h hL x hx
  constructor <;> linarith [largeValue (ι := ι) (L := L), e.shift, exp_pos L,
    neg_le_abs (s:ℝ), le_abs_self (s:ℝ)]

def cartesian : Ambient (axes Q I) s X where
  ceiling := right Q I
  origin := exp L / 4
  windows := Fintype.card ι + 4
  bounds := by
    intro i n hn
    refine ⟨axes_positive h.modulus i n hn, ?_⟩
    rw [axes_eq h.modulus] at hn
    exact (mem_Ioc.mp hn).2
  size := by
    have hb := ceiling_product h
    rw [show scale Q M = exp L from (exp_log h.scale_pos).symm.trans (congrArg exp hL)] at hb
    change _ ≤ factor (Fintype.card ι) * exp L at hb
    exact_mod_cast (hb.trans (show factor (Fintype.card ι) * exp L ≤ (X:ℝ) by
      linarith [e.lower, largeValue (ι := ι) (L := L), exp_pos L]))
  pos := by positivity
  upper := by
    rw [windowSize (ι := ι) (L := L)]
    linarith [e.lower, largeValue (ι := ι) (L := L), e.shift, exp_pos L, neg_le_abs (s:ℝ)]
  range := by
    intro x hx
    rw [windowSize (ι := ι) (L := L)]
    exact e.shifted_bounds h hL x hx

theorem product (x : Option ι → ℕ) (hx : x ∈ ambient Q I) : (∏ i, x i) ∈ Ioc 0 X := by
  obtain ⟨hl, hu⟩ := product_bounds h hL x hx
  rw [mem_Ioc]
  constructor
  · exact_mod_cast (exp_pos L).trans_le hl
  · exact_mod_cast (show ((∏ i, x i : ℕ) : ℝ) ≤ X by
      linarith [e.lower, largeValue (ι := ι) (L := L), exp_pos L])

theorem shifted_log (x : Option ι → ℕ) (hx : x ∈ ambient Q I) :
    shiftedValue s x ∈ Ioc 0 X ∧ L/2 ≤ log (shiftedValue s x) := by
  obtain ⟨hl, hu⟩ := e.shifted_bounds h hL x hx
  have hp : 0 < (↑(∏ i, x i):ℝ) + s := by linarith [exp_pos L]
  have hi : 0 ≤ ((∏ i, x i : ℕ) : ℤ) + s := by exact_mod_cast hp.le
  have he : (shiftedValue s x:ℝ) = (↑(∏ i, x i):ℝ) + s := by
    unfold shiftedValue
    exact_mod_cast Int.toNat_of_nonneg hi
  rw [← he] at hp hl hu
  refine ⟨mem_Ioc.mpr ⟨Nat.cast_pos.mp hp, ?_⟩,
    e.originLog.trans (log_le_log (by positivity) hl.le)⟩
  exact_mod_cast (show (shiftedValue s x:ℝ) ≤ X by
    linarith [e.lower, largeValue (ι := ι) (L := L), exp_pos L])

theorem window (x : ℝ)
    (hx : x ∈ starts (e.cartesian h hL).origin (e.cartesian h hL).windows) :
    L/2 ≤ log x ∧ log x ≤ 2*L := by
  change x ∈ starts (exp L / 4) (Fintype.card ι + 4) at hx
  obtain ⟨hl, hu⟩ := starts_bound (by positivity) hx
  rw [windowSize (ι := ι) (L := L)] at hu
  have hp : 0 < exp L / 4 := by positivity
  have hxX : x ≤ X := by linarith [e.lower, largeValue (ι := ι) (L := L), exp_pos L]
  exact ⟨e.originLog.trans (log_le_log hp hl), (log_le_log (hp.trans_le hl) hxX).trans
    (by linarith [e.logUpper, e.large])⟩

theorem comparable : BeyondBox.MarkedThreshold.Comparable (e.cartesian h hL) L := by
  refine ⟨?_, by linarith [e.logLower, e.large], by linarith [e.logUpper, e.large],
    e.window h hL⟩
  have hx : 1 < (X:ℝ) := (Real.log_pos_iff (Nat.cast_nonneg _)).mp
    (by linarith [e.logLower, e.large])
  exact_mod_cast hx

def weights {z : ℝ} (hz : overlapConstant 3 * L ^ (-(1:ℝ)/2) ≤ z) (depth : ℕ) :
    WeightInput Q I s z where
  hQ := h.modulus
  hs := e.hs
  X := X
  depth := depth
  positive := e.positive
  product := e.product h hL
  shifted := fun x hx => (e.shifted_log h hL x hx).1
  L := L
  A := 3
  large := e.large
  nonneg := by norm_num
  logProduct := by
    intro t
    obtain ⟨hp,hu⟩ := mem_Ioc.mp (e.product h hL t.val t.property)
    have ht := Nat.cast_pos (α := ℝ) |>.mpr hp
    have hs : 0 < (s.natAbs:ℝ) := Nat.cast_pos.mpr e.hs
    rw [Nat.cast_mul, log_mul ht.ne' hs.ne']
    have hb := log_le_log ht (Nat.cast_le.mpr hu)
    linarith [e.logUpper, e.shiftLog, e.large]
  logPrime := fun t => (e.shifted_log h hL t.val t.property).2
  scale := hz

end Envelope

end BeyondBox.LocalAssembly
