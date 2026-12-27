module

public import BeyondBox.GranvilleTwists.Kernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# A uniform height floor and the finite set of exceptional twists
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.GranvilleTwists
open scoped Classical

namespace BeyondBox.TwistKummer

def cubic (A B : ℤ) (x : ℚ) : ℚ := x^3 + A*x + B

def binary (A B a b : ℤ) : ℤ := b * (a^3 + A*a*b^2 + B*b^3)

def naive (x : ℚ) : ℝ := max |(x.num : ℝ)| (x.den : ℝ)

theorem one_le_naive (x : ℚ) : 1 ≤ naive x :=
  le_trans (by exact_mod_cast x.den_pos : (1:ℝ) ≤ x.den) (le_max_right _ _)

variable {A B a b d : ℤ} {x y : ℚ}

theorem binary_eq (A B a : ℤ) (hb : b ≠ 0) :
    (binary A B a b : ℚ) = cubic A B (a / (b:ℚ)) * (b : ℚ)^4 := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  unfold binary cubic
  push_cast
  field_simp

/-- A rational direction outside the branch locus singles out a unique
signed squarefree twist, and provides an explicit rational ordinate. -/
theorem occurs_iff (hd : Squarefree d) (hb : b ≠ 0) (hq : binary A B a b ≠ 0) :
    (∃ y : ℚ, y ≠ 0 ∧ (d:ℚ) * y^2 = cubic A B (a / (b:ℚ))) ↔
      d = kernel (binary A B a b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  constructor
  · rintro ⟨y, hy, he⟩
    refine kernel_unique hd (mul_ne_zero hy (pow_ne_zero 2 hb')) ?_
    rw [binary_eq A B a hb, ← he]
    ring
  · intro he
    have hm : (squarePart (binary A B a b) : ℚ) ≠ 0 := by
      exact_mod_cast (part_pos hq).ne'
    refine ⟨squarePart (binary A B a b) / (b:ℚ)^2, div_ne_zero hm (pow_ne_zero _ hb'), ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 4 hb')
    rw [← binary_eq A B a hb, he]
    have hx : (binary A B a b : ℚ) =
        kernel (binary A B a b) * (squarePart (binary A B a b) : ℚ)^2 :=
      by exact_mod_cast decomp (binary A B a b)
    rw [hx]
    field_simp

theorem binary_bound {H : ℝ} (ha : |(a:ℝ)| ≤ H) (hb : |(b:ℝ)| ≤ H) :
    |(binary A B a b : ℝ)| ≤ (1 + |(A:ℝ)| + |(B:ℝ)|) * H^4 := by
  have hp := (abs_nonneg _).trans ha
  unfold binary
  push_cast
  rw [abs_mul]
  refine (mul_le_mul hb (abs_add_le _ _) (abs_nonneg _) hp).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (abs_add_le _ _) le_rfl) hp).trans ?_
  simp only [abs_mul, abs_pow]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha 3
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg (A:ℝ)))
    (pow_le_pow_left₀ (abs_nonneg _) hb 2) (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 3) (abs_nonneg (B:ℝ))
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hp).trans_eq (by ring)

theorem twist_bound (hd : Squarefree d) (hy : y ≠ 0)
    (he : (d:ℚ) * y^2 = cubic A B x) :
    |(d:ℝ)| ≤ (1 + |(A:ℝ)| + |(B:ℝ)|) * naive x ^ 4 := by
  let q := binary A B x.num x.den
  have hb : (x.den:ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hb' : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hq : q ≠ 0 := by
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne_zero
    suffices (q : ℚ) ≠ 0 by exact_mod_cast this
    unfold q
    rw [binary_eq A B _ hb, Int.cast_natCast, Rat.num_div_den, ← he]
    exact mul_ne_zero (mul_ne_zero hd' (pow_ne_zero _ hy)) (pow_ne_zero _ hb')
  have hk : d = kernel q := (occurs_iff hd hb hq).mp
    ⟨y, hy, by rw [Int.cast_natCast, Rat.num_div_den, he]⟩
  have he' : (q : ℝ) = d * (squarePart q : ℝ)^2 := by
    rw [hk]
    exact_mod_cast decomp q
  have hle : |(d : ℝ)| ≤ |(q : ℝ)| := by
    rw [he', abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (squarePart q))]
    have hm : 1 ≤ (squarePart q : ℝ) := by exact_mod_cast part_pos hq
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hm)
  refine hle.trans (binary_bound (le_max_left _ _) ?_)
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_max_right _ _

/-- Silverman's comparison is needed on the fixed curve only.
The input uses a fixed error bound after identifying twists over the algebraic closure. -/
theorem height_floor (hd : Squarefree d) (hy : y ≠ 0)
    (he : (d:ℚ) * y^2 = cubic A B x) {h C : ℝ} (hc : log (naive x) ≤ 2*h+C) :
    log |(d:ℝ)| / 8 - (log (1 + |(A:ℝ)| + |(B:ℝ)|) + 4*C) / 8 ≤ h := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hx : 0 < naive x := zero_lt_one.trans_le (one_le_naive x)
  have hl := log_le_log (abs_pos.mpr hd') (twist_bound hd hy he)
  rw [log_mul (by positivity) (pow_ne_zero _ hx.ne'), log_pow, Nat.cast_ofNat] at hl
  linarith

/-- In particular, the twists with a point of height zero off the
common two-torsion lie in a fixed finite interval. -/
theorem finite_low_twists (A B : ℤ) (C : ℝ) :
    {d : ℤ | Squarefree d ∧ ∃ x y : ℚ,
      y ≠ 0 ∧ (d:ℚ) * y^2 = cubic A B x ∧ log (naive x) ≤ C}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (log (1 + |(A:ℝ)| + |(B:ℝ)|) + 4*C))
  refine (Set.finite_Icc (-(N:ℤ)) (N:ℤ)).subset ?_
  rintro d ⟨hd, x, y, hy, he, hx⟩
  have hh := height_floor hd hy he (h := 0) (C := C) (by simpa using hx)
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hb : |(d:ℝ)| ≤ N := le_trans ((log_le_iff_le_exp (abs_pos.mpr hd')).mp
    (by linarith only [hh])) hN.le
  have h := abs_le.mp hb
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end BeyondBox.TwistKummer
