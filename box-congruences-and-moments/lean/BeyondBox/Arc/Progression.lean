module

public import BeyondBox.Arc.Reduce

/-!
# The distribution estimate for every progression, including non-coprime ones
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Arc

variable {r : ℚ} {d i j : ℕ} {a z t : ℤ}

variable {α u l : ℝ}

open Sieve

theorem cut {X : ℝ} (hx : 0 ≤ X) {d : ℕ} (hd : 0 < d) :
    ((⌊X⌋₊ / d:ℕ):ℝ) ≤ X/d ∧
    X / d ≤ ((⌊X⌋₊ / d:ℕ):ℝ)+1 := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  refine ⟨Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hx) hp.le),?_⟩
  have ht : ((⌊X⌋₊+1:ℕ):ℝ) ≤ (((⌊X⌋₊/d : ℕ) : ℝ)+1)*d := by
    exact_mod_cast (show ⌊X⌋₊+1 ≤ (⌊X⌋₊/d+1)*d by
      rw [add_mul,one_mul]; exact Nat.lt_div_mul_add hd)
  rw [Nat.cast_add,Nat.cast_one] at ht
  exact (div_le_iff₀ hp).mpr ((Nat.lt_floor_add_one X).le.trans ht)

theorem progression (r : ℚ) (u : ℝ) {X : ℝ} (hx : 0 ≤ X) (h₀ : 0 ≤ l) (h₁ : l ≤ 1) :
    Distribution (hits r u l ⌊X⌋₊) (X*l) (4 + 3*X/r.den + r.den*l) := by
  intro d hd
  rw [dilate _ _ _ _ hd,← Rat.cast_natCast (α := ℝ),← Rat.cast_mul,Rat.cast_natCast]
  let b : ℚ := r*d
  have he := discrepancy (exact_rotation b) h₀ h₁ u (⌊X⌋₊/d)
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hb : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
  have hm : (b.den:ℝ) ≤ r.den := by exact_mod_cast (denominators r hd).1
  have hm' : (r.den:ℝ) ≤ b.den*d := by exact_mod_cast (denominators r hd).2
  obtain ⟨ht,ht'⟩ := cut hx hd
  have hk : ((⌊X⌋₊/d:ℕ):ℝ)/b.den ≤ X/r.den := by
    refine (div_le_div_of_nonneg_right ht hb.le).trans ?_
    rw [← div_mul_eq_div_div,mul_comm (d:ℝ)]
    exact div_le_div_of_nonneg_left hx hp hm'
  rw [mul_div_right_comm X,abs_le, mul_div_assoc (3:ℝ) X]
  rw [abs_le] at he
  change _ ≤ count (b:ℝ) _ _ _ - _ ∧ count (b:ℝ) _ _ _ - _ ≤ _
  constructor <;> linarith [mul_le_mul_of_nonneg_right hm h₀,
    mul_le_mul_of_nonneg_right ht h₀,mul_le_mul_of_nonneg_right ht' h₀]

end Arc

end BeyondBox.Pairs
