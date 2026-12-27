module

public import BeyondBox.DoublePell.Lower
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Scaling a quadratic representative and taking a sufficiently large Pell unit
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d A K : ℕ} {α : ℝ} {a z : ℤ√(d : ℤ)}

theorem InField.large (hf : InField d α) (hα : 0 < α) :
    ∃ (A : ℕ) (a : ℤ√(d : ℤ)), 0 < A ∧ posEmb a = (A : ℝ)*α ∧ 1 ≤ posEmb a := by
  obtain ⟨B,b,hB,hb⟩ := hf
  have h : 0 < posEmb b := hb.symm ▸ (by positivity : 0 < (B : ℝ)*α)
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / posEmb b)
  have hk' : 0 < k := by exact_mod_cast (lt_trans (by positivity : 0 < 1 / posEmb b) hk)
  refine ⟨k*B,(k : ℤ√(d : ℤ))*b,Nat.mul_pos hk' hB,?_,?_⟩
  · rw [map_mul,map_natCast,hb,Nat.cast_mul,mul_assoc]
  · rw [map_mul,map_natCast]
    exact ((div_lt_iff₀ h).mp hk).le

theorem pell_large (hd : 0 < d) (hs : ¬ IsSquare d) (B : ℝ) :
    ∃ z : ℤ√(d : ℤ), 1 < posEmb z ∧ B ≤ posEmb z ∧ negEmb z = (posEmb z)⁻¹ := by
  obtain ⟨w,_,_,hw,he,_⟩ := pell_exists hd hs
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max 1 B) hw
  refine ⟨w^n,?_,?_,?_⟩
  · rw [map_pow]
    exact (le_max_left _ _).trans_lt hn
  · rw [map_pow]
    exact (le_max_right _ _).trans hn.le
  · apply eq_inv_of_mul_eq_one_right
    rw [map_pow,map_pow,← mul_pow,he,one_pow]

/-- A unit absorbing all fixed constants in the general construction. -/
structure Choice (A K : ℕ) (a z : ℤ√(d : ℤ)) : Prop where
  inv : negEmb z = (posEmb z)⁻¹
  eight : 8 ≤ posEmb z
  denom : 2 * (A : ℝ) ≤ posEmb z
  rank : (K : ℝ) ≤ posEmb z
  large : 1 ≤ posEmb a
  posControl : |posEmb a| ≤ posEmb z
  negControl : |negEmb a| ≤ posEmb z
  coeff : |(a.im : ℝ)| ≤ posEmb z

theorem choose_unit (hd : 0 < d) (hs : ¬ IsSquare d) (A K : ℕ)
    (ha : 1 ≤ posEmb a) : ∃ z : ℤ√(d : ℤ), Choice A K a z := by
  obtain ⟨w,_,h,h'⟩ := pell_large hd hs
    (8 + 2*(A : ℝ) + K + |posEmb a| + |negEmb a| + |(a.im : ℝ)|)
  have hA := Nat.cast_nonneg (α := ℝ) A
  have hK := Nat.cast_nonneg (α := ℝ) K
  have hp := abs_nonneg (posEmb a)
  have hn := abs_nonneg (negEmb a)
  have hi := abs_nonneg (a.im : ℝ)
  exact ⟨w,h',by linarith,by linarith,by linarith,ha,by linarith,by linarith,by linarith⟩

theorem Choice.gt (c : Choice A K a z) : 1 < posEmb z := by linarith [c.eight]

theorem Choice.pos (c : Choice A K a z) : 0 < posEmb z := zero_lt_one.trans c.gt

theorem Choice.dominate (c : Choice A K a z) {m : ℕ} (hm : 0 < m) :
    |negEmb (a*z^m)| < posEmb (a*z^m) ∧
    |posEmb (a*z^m)| + |negEmb (a*z^m)| ≤ posEmb z ^ (m+2) := by
  have hz := c.pos
  have hge : posEmb z ≤ posEmb z ^ m := le_self_pow₀ c.gt.le hm.ne'
  have he : |negEmb (a*z^m)| ≤ 1 := by
    rw [map_mul,map_pow,c.inv,abs_mul,abs_pow,abs_inv,abs_of_pos hz,inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (c.negControl.trans hge)
  have hp : posEmb z ≤ posEmb (a*z^m) := by
    rw [map_mul,map_pow]
    exact hge.trans (le_mul_of_one_le_left (by positivity) c.large)
  refine ⟨he.trans_lt (c.gt.trans_le hp), ?_⟩
  have he' : |posEmb (a*z^m)| ≤ posEmb z^(m+1) := by
    rw [map_mul,map_pow,abs_mul,abs_pow,abs_of_pos hz,pow_succ']
    exact mul_le_mul_of_nonneg_right c.posControl (by positivity)
  have hn : 1 ≤ posEmb z ^ (m+1) := one_le_pow₀ c.gt.le
  rw [pow_succ]
  nlinarith [c.eight]

end BeyondBox.DoublePell
