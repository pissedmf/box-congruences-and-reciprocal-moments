module

public import BeyondBox.ProjectedBoxes.Short

/-!
# Balancing the cutoffs at the visibility threshold
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open Real

/-- The unrounded first cutoff and the error at epsilon precision. -/
def cutoff (q : ℕ) (I J : Band) : ℝ := √(area I J) * (q:ℝ)^(-(3/4:ℝ))

def errorScale (q : ℕ) (I J : Band) (ε : ℝ) : ℝ :=
  √(area I J) * (q:ℝ)^(-(1/4:ℝ) + ε)

variable {q : ℕ} {I J : Band}

theorem cutoff_identity (hq : 1 < q) (I J : Band) :
    cutoff q I J ^ 2 * √q = area I J / q := by
  have h : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [cutoff, mul_pow, Real.sq_sqrt (area_nn I J), Real.sqrt_eq_rpow, mul_assoc,
    ← Real.rpow_mul_natCast h.le, ← Real.rpow_add h]
  rw [show -(3/4:ℝ)*((2:ℕ):ℝ) + 1/2 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]

theorem scale_identity (hq : 1 < q) (I J : Band) (ε : ℝ) :
    cutoff q I J * √q * (q:ℝ)^ε = errorScale q I J ε := by
  have h : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [cutoff, errorScale, Real.sqrt_eq_rpow (q:ℝ), mul_assoc, mul_assoc,
    ← Real.rpow_add h, ← Real.rpow_add h]
  congr 2
  ring

structure Balance (q t r : ℕ) (I J : Band) : Prop where
  one : 1 ≤ cutoff q I J
  pos : 0 < t
  tr : t ≤ r
  rq : r ≤ q
  large : 2 ≤ r
  covers : q ≤ r^2
  lower : (t:ℝ) ≤ cutoff q I J
  upper : (r:ℝ) ≤ 2 * √q
  tail : area I J / q / t ≤ 2 * (cutoff q I J * √q)

theorem balance (hq : 1 < q) (hI : I.top ≤ q) (hJ : J.top ≤ q)
    (ha : (q:ℝ)^(3/2:ℝ) ≤ area I J) :
    Balance q ⌊cutoff q I J⌋₊ ⌈√(q:ℝ)⌉₊ I J := by
  let x := cutoff q I J
  let r := ⌈√(q:ℝ)⌉₊
  let t := ⌊x⌋₊
  have h : 1 < (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := zero_lt_one.trans h
  have hs : 1 < √q := by simpa using Real.sqrt_lt_sqrt zero_le_one h
  have hx : 0 ≤ x := by unfold x cutoff; positivity
  have he : x^2 * √q = area I J / q := cutoff_identity hq I J
  have h₁ : 1 ≤ x := by
    have h₂ : √q ≤ x^2*√q := by
      rw [he, le_div_iff₀ hp]
      refine le_trans (le_of_eq ?_) ha
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hp.ne', show (1/2:ℝ)+1 = 3/2 by norm_num]
    have h₃ := (mul_le_mul_iff_left₀ (zero_lt_one.trans hs)).mp
      (show 1 * √q ≤ x^2 * √q by simpa using h₂)
    nlinarith
  have hx' : x ≤ √q := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hp.le]
    calc
      x^2 ≤ x^2 * √q := le_mul_of_one_le_right (sq_nonneg _) hs.le
      _ = area I J / q := he
      _ ≤ _ := (div_le_iff₀ hp).mpr (by
        unfold area
        exact_mod_cast Nat.mul_le_mul (I.le_top.trans hI) (J.le_top.trans hJ))
  have hr : √q ≤ r := Nat.le_ceil _
  have ht : (t:ℝ) ≤ x := Nat.floor_le hx
  have ht' : 0 < t := Nat.floor_pos.mpr h₁
  refine ⟨h₁,ht',(Nat.cast_le (α := ℝ)).mp (ht.trans (hx'.trans hr)),
    Nat.ceil_le.mpr ?_,Nat.lt_ceil.mpr (by simpa using hs),?_,ht,?_,?_⟩
  · apply Real.sqrt_le_iff.mpr
    exact ⟨hp.le,by nlinarith⟩
  · exact_mod_cast (Real.sqrt_le_iff.mp hr).2
  · have hr' : (r:ℝ) < √q + 1 := Nat.ceil_lt_add_one (by positivity)
    change (r:ℝ) ≤ 2*√q
    linarith
  · have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht'
    have ht₂ : x ≤ 2*(t:ℝ) := by
      have : x < (t:ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    change area I J / q / t ≤ 2 * (x*√q)
    rw [div_le_iff₀ (Nat.cast_pos.mpr ht'), ← he]
    convert mul_le_mul_of_nonneg_right ht₂ (mul_nonneg hx (Real.sqrt_nonneg q)) using 1 <;> ring

end BeyondBox.ProjectedBoxes
