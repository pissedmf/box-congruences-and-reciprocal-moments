module

public import BeyondBox.DoublePell.NormIdentity
public import BeyondBox.DoublePell.Factors

/-!
# Uniform control of the four factors along a unit orbit
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d : ℕ} {α : ℝ} {z : ℤ√(d : ℤ)}

/-- Translates of a fixed element by an expanding unit have linearly bounded coordinates. -/
theorem orbit_coords (hd : 0 < d) (hz : posEmb z * negEmb z = 1) (hp : 1 ≤ posEmb z)
    (w : ℤ√(d : ℤ)) :
    |((w*z).re : ℝ)| ≤ (|posEmb w|+|negEmb w|)*posEmb z ∧
    |((w*z).im : ℝ)| ≤ (|posEmb w|+|negEmb w|)*posEmb z := by
  have ht := zero_lt_one.trans_le hp
  have hn : |negEmb z| ≤ posEmb z := by
    rw [eq_inv_of_mul_eq_one_right hz,abs_inv,abs_of_pos ht]
    exact (inv_le_one_of_one_le₀ hp).trans hp
  apply coords_le hd
  · rw [map_mul,abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) ht.le
  · rw [map_mul,abs_mul]
    exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) hn (abs_nonneg _) (by positivity)

namespace NormPair

variable (p : NormPair d α)

def wSize : ℝ := |posEmb p.w| + |negEmb p.w| + |(p.D : ℝ)|

def eSize : ℝ := |posEmb p.e| + |negEmb p.e|

def M : ℝ := 1 + (2 * |(p.k : ℝ)| + 1)*p.wSize + (2 * |(p.A : ℝ)| + 1)*p.eSize

theorem bound : 1 ≤ p.M ∧ (2 * |(p.k : ℝ)| + 1)*p.wSize ≤ p.M ∧
    (2 * |(p.A : ℝ)| + 1)*p.eSize ≤ p.M := by
  have hw : 0 ≤ (2 * |(p.k : ℝ)| + 1)*p.wSize := by unfold wSize; positivity
  have he : 0 ≤ (2 * |(p.A : ℝ)| + 1)*p.eSize := by unfold eSize; positivity
  unfold M
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem control {a b c : ℤ} {T P : ℝ} (hP : 0 ≤ P)
    (hu : (2 * |(a : ℝ)| + 1) * T ≤ p.M)
    (hb : |(b : ℝ)| ≤ T*P) (hc : |(c : ℝ)| ≤ T*P) :
    Split (p.M*P) (2*a*b*c) := by
  have hu' := mul_le_mul_of_nonneg_right hu hP
  have hT := (abs_nonneg _).trans hb
  have hT' := mul_nonneg (abs_nonneg (a : ℝ)) hT
  refine ⟨2*a*b,c,?_,?_,rfl⟩
  · push_cast
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*|(a : ℝ)|)).trans
    linarith
  · linarith

theorem split_num (hd : 0 < d) (hz : posEmb z * negEmb z = 1) (hp : 1 ≤ posEmb z) :
    Split (p.M * posEmb z) (p.num (p.w*z)) := by
  have hw := (orbit_coords hd hz hp p.w).1
  have hD := le_mul_of_one_le_right (abs_nonneg (p.D : ℝ)) hp
  apply p.control (zero_le_one.trans hp) p.bound.2.1
  · rw [Int.cast_sub]
    apply (abs_sub _ _).trans
    unfold wSize
    rw [add_mul]
    exact add_le_add hw hD
  · rw [Int.cast_add]
    apply (abs_add_le _ _).trans
    unfold wSize
    rw [add_mul]
    exact add_le_add hw hD

theorem split_den (hd : 0 < d) (hz : posEmb z * negEmb z = 1) (hp : 1 ≤ posEmb z) :
    Split (p.M * posEmb z) (p.den (p.e*z)) := by
  obtain ⟨hr,hi⟩ := orbit_coords hd hz hp p.e
  exact p.control (zero_le_one.trans hp) p.bound.2.2 hr hi

end NormPair

end BeyondBox.DoublePell
