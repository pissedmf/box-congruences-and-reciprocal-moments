module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Separation for blocks with one varying prime exponent
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PowerProbability

private theorem separated_of_common {a b : ℤ} {u w D : ℕ} {T : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hD : 0 < D) (hT : (D : ℝ) ≤ T)
    (huD : u ∣ D) (hwD : w ∣ D) (hne : (a : ℝ) / u ≠ (b : ℝ) / w) :
    1 / T ≤ |(a : ℝ) / u - (b : ℝ) / w| := by
  obtain ⟨k, hk⟩ := huD
  obtain ⟨l, hl⟩ := hwD
  have hx : (a : ℝ) / u * D = ↑(a * ↑k) := by
    rw [hk, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    simp
  have hy : (b : ℝ) / w * D = ↑(b * ↑l) := by
    rw [hl, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    simp
  have he : ((a : ℝ) / u - (b : ℝ) / w) * D = ↑(a * ↑k - b * ↑l) := by
    rw [sub_mul, hx, hy, Int.cast_sub]
  have hne' : a * (k : ℤ) - b * (l : ℤ) ≠ 0 := by
    intro heq
    rw [heq, Int.cast_zero] at he
    exact (mul_ne_zero (sub_ne_zero.mpr hne) (by positivity)) he
  have hD' : (0 : ℝ) < D := by positivity
  refine (one_div_le_one_div_of_le hD' hT).trans ((div_le_iff₀ hD').mpr ?_)
  rw [← abs_of_pos hD', ← abs_mul, he]
  exact_mod_cast Int.one_le_abs hne'

private theorem separated_of_le {a b : ℤ} {v p i j m n : ℕ} {Q H : ℝ}
    (hp : 0 < p) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n) (hij : i ≤ j)
    (hnQ : (↑(v * p^j * n) : ℝ) ≤ Q) (hmH : (m : ℝ) < H)
    (hne : (a : ℝ) / ↑(v * p^i * m) ≠ (b : ℝ) / ↑(v * p^j * n)) :
    1 / (Q * H) ≤ |(a : ℝ) / ↑(v * p^i * m) - (b : ℝ) / ↑(v * p^j * n)| := by
  refine separated_of_common (D := v * p^j * n * m) (by positivity) (by positivity)
    (by positivity) ?_ ?_ (dvd_mul_right _ _) hne
  · rw [Nat.cast_mul]
    exact mul_le_mul hnQ hmH.le (by positivity) (le_trans (by positivity) hnQ)
  · exact mul_dvd_mul_right ((dvd_mul_of_dvd_left (mul_dvd_mul_left v
      (Nat.pow_dvd_pow p hij)) n)) m

/-- If only one prime exponent varies, a common denominator costs just one extra
cofactor. In a block with cofactors less than `H = R * M` this gives the claimed spacing. -/
theorem separation {a b : ℤ} {v p i j m n : ℕ} {Q H : ℝ}
    (hp : 0 < p) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n)
    (hmQ : (↑(v * p^i * m) : ℝ) ≤ Q) (hnQ : (↑(v * p^j * n) : ℝ) ≤ Q)
    (hmH : (m : ℝ) < H) (hnH : (n : ℝ) < H)
    (hne : (a : ℝ) / ↑(v * p^i * m) ≠ (b : ℝ) / ↑(v * p^j * n)) :
    1 / (Q * H) ≤ |(a : ℝ) / ↑(v * p^i * m) - (b : ℝ) / ↑(v * p^j * n)| := by
  rcases Nat.le_total i j with hij | hji
  · exact separated_of_le hp hv hm hn hij hnQ hmH hne
  · rw [abs_sub_comm]
    exact separated_of_le hp hv hn hm hji hmQ hnH hne.symm

end BeyondBox.PowerProbability
