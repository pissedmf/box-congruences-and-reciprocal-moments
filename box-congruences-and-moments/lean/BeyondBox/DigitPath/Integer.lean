module

public import BeyondBox.DigitPath.Base

/-!
# Integer cutoffs for rational powers
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


/-- An exact finite integer search for a floor, used only with 0 < a ≤ b. -/
def integerFloor (q a b : ℕ) :=
  ((range (q+1)).filter (fun i => i^b ≤ q^a)).sup id

theorem root_power (q a b : ℕ) {x : ℝ} (he : x*b = a) :
    ((q:ℝ)^x)^b = (q:ℝ)^a := by
  rw [← Real.rpow_mul_natCast (by positivity),he,Real.rpow_natCast]

theorem root_cmp (q a b : ℕ) (hb : b ≠ 0) {x : ℝ} (he : x*b = a) (i : ℕ) :
    i^b ≤ q^a ↔ (i:ℝ) ≤ (q:ℝ)^x := by
  have hh := root_power q a b he
  constructor
  · intro hi
    by_contra! hl
    have hu := pow_lt_pow_left₀ hl (by positivity) hb
    rw [hh] at hu
    exact hu.not_ge (by exact_mod_cast hi)
  intro hi
  have hu := pow_le_pow_left₀ (by positivity) hi b
  rw [hh] at hu
  exact_mod_cast hu

theorem integerFloor_eq (q a b : ℕ) (hq : 0 < q) (hb : b ≠ 0) {x : ℝ}
    (hx : x ≤ 1) (he : x*b = a) :
    integerFloor q a b = ⌊(q:ℝ)^x⌋₊ := by
  have ht : (q:ℝ)^x ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) hx).trans (Real.rpow_one _).le
  have hu := Nat.floor_le (show 0 ≤ (q:ℝ)^x by positivity)
  have hl : ⌊(q:ℝ)^x⌋₊ ≤ q := by exact_mod_cast hu.trans ht
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact (Nat.le_floor ((root_cmp _ _ _ hb he i).mp (mem_filter.mp hi).2))
  exact Finset.le_sup (f:=id) (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hl),(root_cmp _ _ _ hb he _).mpr hu⟩)

theorem fifth_cutoff (q : ℕ) (v : ℚ) (hv : 0 ≤ v) :
    (q:ℚ) < v^5 ↔ (q:ℝ)^(0.2:ℝ) < (v:ℝ) := by
  have he : ((q:ℝ)^(0.2:ℝ))^5 = q := by
    rw [root_power q 1 5 (by norm_num : (0.2:ℝ)*((5:ℕ):ℝ) = ((1:ℕ):ℝ)),pow_one]
  have hv' : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  constructor
  · intro hh
    by_contra! hl
    have hu := pow_le_pow_left₀ hv' hl 5
    rw [he] at hu
    have hh' : (q:ℝ) < (v:ℝ)^5 := by exact_mod_cast hh
    exact hh'.not_ge hu
  intro hh
  have hu := pow_lt_pow_left₀ hh (by positivity) (by norm_num : (5:ℕ) ≠ 0)
  rw [he] at hu
  apply Rat.cast_lt (K:=ℝ) |>.mp
  push_cast
  exact hu

end BeyondBox.DigitPath
