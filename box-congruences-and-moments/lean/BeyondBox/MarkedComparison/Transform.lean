module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A finite interval transform with a common logarithmic majorant
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

/-- Primitive root for the interval transform. -/
def root (n : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / n)

private theorem root_pow (n j : ℕ) :
    root n ^ j = Complex.exp (Complex.I * ((2 * (π * j / n) : ℝ) : ℂ)) := by
  rw [root, ← Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

@[simp] theorem norm_root_pow (n j : ℕ) : ‖root n ^ j‖ = 1 := by
  rw [root_pow, Complex.norm_exp_I_mul_ofReal]

theorem root_orthogonal {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ j ∈ range n, (root n ^ j) ^ a * ((root n ^ j)⁻¹) ^ b =
      if a = b then (n : ℂ) else 0 := by
  have hr : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have hb0 : root n ^ b ≠ 0 := norm_pos_iff.mp (by rw [norm_root_pow]; norm_num)
  have eq : ∀ j : ℕ, (root n ^ j) ^ a * ((root n ^ j)⁻¹) ^ b =
      (root n ^ a / root n ^ b) ^ j := by
    intro j
    rw [inv_pow, div_pow, div_eq_mul_inv, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm j a, Nat.mul_comm j b]
  simp_rw [eq]
  split_ifs with h
  · simp [h, div_self hb0]
  · have hne : root n ^ a / root n ^ b ≠ 1 := fun e =>
      h (hr.pow_inj ha hb ((div_eq_one_iff_eq hb0).mp e))
    rw [geom_sum_eq hne, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a n, Nat.mul_comm b n,
      pow_mul, pow_mul, hr.pow_eq_one]
    simp

/-- Normalized Fourier coefficient of the initial segment of length d. -/
def prefixCoeff (n d j : ℕ) : ℂ := (∑ a ∈ range d, (root n ^ j) ^ a) / n

theorem prefix_inversion {n b d : ℕ} (hb : b < n) (hd : d ≤ n) :
    ∑ j ∈ range n, prefixCoeff n d j * ((root n ^ j)⁻¹) ^ b =
      if b < d then (1 : ℂ) else 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [prefixCoeff, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  have e : ∀ a ∈ range d, ∑ j ∈ range n, (root n ^ j) ^ a * ((root n ^ j)⁻¹) ^ b =
      if a = b then (n : ℂ) else 0 := fun _ ha =>
        root_orthogonal (lt_of_lt_of_le (mem_range.mp ha) hd) hb
  rw [sum_congr rfl e, sum_ite_eq']
  simp only [mem_range]
  split <;> simp [hn]

/-- This majorant is independent of the endpoint and hence of the residual tuple. -/
def envelope (n j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹ + ((n - j : ℕ) : ℝ)⁻¹

theorem envelope_nonneg (n j : ℕ) : 0 ≤ envelope n j := by
  unfold envelope
  positivity

theorem envelope_sum (n : ℕ) :
    ∑ j ∈ range n, envelope n j ≤ 2 * (1 + log n) := by
  let f (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have e : ∑ j ∈ range n, ((n - j : ℕ) : ℝ)⁻¹ = ∑ j ∈ range n, f j := by
    rw [← sum_range_reflect f n]
    refine sum_congr rfl fun j hj => ?_
    have hjn := mem_range.mp hj
    rw [show n - j = n - 1 - j + 1 by omega]
    simp only [f, Nat.cast_add, Nat.cast_one]
  simp only [envelope, sum_add_distrib, e]
  have h : ∑ j ∈ range n, f j ≤ 1 + log n := by
    have := harmonic_le_one_add_log n
    simpa [harmonic, f] using this
  exact (add_le_add h h).trans_eq (two_mul _).symm

private theorem root_chord {n j : ℕ} (hj : j < n) :
    4 * (min j (n - j) : ℕ) ≤ (n : ℝ) * ‖root n ^ j - 1‖ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let m : ℕ := min j (n - j)
  have hm : (m : ℝ) * 2 ≤ n := by exact_mod_cast (show m * 2 ≤ n by unfold m; omega)
  have hπ : 0 < π := Real.pi_pos
  have hθ : π * m / n ≤ π / 2 := by
    rw [div_le_div_iff₀ hn (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hm hπ.le
  have he : sin (π * j / n) = sin (π * m / n) := by
    by_cases hs : j ≤ n - j
    · simp [m, min_eq_left hs]
    · rw [show m = n - j from min_eq_right (by omega), Nat.cast_sub hj.le,
        show π * ((n : ℝ) - j) / n = π - π * j / n by field_simp, sin_pi_sub]
  rw [root_pow, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    he, Real.norm_eq_abs]
  calc
    _ = n * (2 * (2 / π * (π * m / n))) := by change 4 * (m : ℝ) = _; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (Real.mul_le_sin (by positivity) hθ)
        (by norm_num : (0 : ℝ) ≤ 2)).trans (le_abs_self _)) hn.le

theorem prefixCoeff_le {n j d : ℕ} (hj : j < n) (hd : d ≤ n) :
    ‖prefixCoeff n d j‖ ≤ envelope n j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold prefixCoeff envelope
  rw [norm_div, Complex.norm_natCast]
  by_cases hj₀ : j = 0
  · subst j
    simp only [pow_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast, Nat.cast_zero, zero_add, inv_one]
    exact (div_le_one_of_le₀ (by exact_mod_cast hd) hn.le).trans (le_add_of_nonneg_right (by positivity))
  have hm : 0 < (min j (n - j) : ℕ) := by omega
  have hm' : (0 : ℝ) < ↑(min j (n - j)) := by exact_mod_cast hm
  have hr : root n ^ j ≠ 1 := fun h =>
    hj₀ ((Complex.isPrimitiveRoot_exp n (by omega)).pow_inj hj (by omega : 0 < n)
      (by simpa [root] using h))
  have hc := root_chord hj
  have hu := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  rw [geom_sum_eq hr, norm_div, div_div]
  have hb : ‖(root n ^ j) ^ d - 1‖ ≤ 2 := by
    simpa [norm_pow, show ‖root n‖ = 1 by simpa using norm_root_pow n 1,
      show (2:ℝ) = 1 + 1 by norm_num] using norm_sub_le ((root n ^ j) ^ d) 1
  calc
    _ ≤ (2 : ℝ) / (4 * ↑(min j (n - j))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by rwa [mul_comm _ (n : ℝ)]) (by norm_num))
    _ = (2 * (min j (n - j) : ℕ) : ℝ)⁻¹ := by field_simp; ring
    _ ≤ _ := by
      by_cases hs : j ≤ n - j
      · rw [min_eq_left hs]
        have h1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      · rw [min_eq_right (by omega : n - j ≤ j)]
        have h1 : (0 : ℝ) < ↑(n - j) := by exact_mod_cast (by omega : 0 < n - j)
        apply le_add_of_nonneg_of_le (by positivity)
        exact (inv_le_inv₀ (by positivity) h1).mpr (by linarith)

end BeyondBox.MarkedComparison
