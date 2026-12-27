module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Strict entropy gaps and the choice of Poisson block parameters
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real

def antiSize (r : ℕ) (h : ℝ) : ℝ :=
  exp (-(h * ((24*h+1) / (log (↑(r+1:ℕ)) - h) + 24)) - 1)

structure Rates (r : ℕ) (b C : ℝ) where
  h : ℝ
  m : ℕ
  d : ℕ
  B : ℝ
  z : ℝ
  hr : 0 < r
  hb : 1 < b
  hC : 0 ≤ C
  hlow : b < h
  hhigh : h < log (↑(r+1:ℕ))
  hm : 0 < m
  even : Even m
  small : 4 / sqrt m ≤ antiSize r h
  hd : 0 < d
  hB : 0 < B
  size : b * B < d * h
  hz : 0 < z
  hz' : z ≤ 1
  low : (B-C) * (z-1) - d * log z ≤ -2 * (m + 24 : ℝ)
  wide : 1 ≤ B-C
  sep : 2 < exp (d*h)

theorem rates_nonempty {r : ℕ} {b C : ℝ} (hr : 0 < r)
    (hb : 1 < b) (hb' : b < log (↑(r+1:ℕ))) (hC : 0 ≤ C) :
    Nonempty (Rates r b C) := by
  obtain ⟨h, bh, hu⟩ := exists_between hb'
  have hp : 1 < h := hb.trans bh
  have hb0 : 0 < b := by linarith
  have hh : 0 < h := by linarith
  obtain ⟨t, ht, ht'⟩ := exists_between ((one_lt_div hb0).mpr bh)
  have ht0 : 0 < t := by linarith
  obtain ⟨z, hz, hz'⟩ := exists_between (inv_lt_one_of_one_lt₀ ht)
  have hz0 : 0 < z := lt_trans (by positivity) hz
  have hz1 : z⁻¹ < t := (inv_lt_comm₀ hz0 ht0).mpr hz
  have hl : 0 < log z - t * (z-1) := by
    have hlog := log_le_sub_one_of_pos (inv_pos.mpr hz0)
    rw [Real.log_inv] at hlog
    have hz2 := mul_pos (sub_pos.mpr hz1) (sub_pos.mpr hz')
    have he : z⁻¹*z = 1 := inv_mul_cancel₀ hz0.ne'
    nlinarith
  have hac : 0 < antiSize r h := exp_pos _
  obtain ⟨n, hn⟩ := exists_nat_gt ((4 / antiSize r h)^2)
  let m := n + n
  have hm : (4 / antiSize r h)^2 < (m:ℝ) := by
    unfold m
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm' : 0 < m := by exact_mod_cast lt_of_le_of_lt (sq_nonneg _) hm
  have hs : 4 / sqrt m ≤ antiSize r h := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hac]
    exact Real.le_sqrt_of_sq_le hm.le
  obtain ⟨d, hd⟩ := exists_nat_gt (max (C+1)
    ((2 * (m + 24 : ℝ) + C*(1-z)) / (log z - t*(z-1))))
  obtain ⟨hd1, hd2⟩ := max_lt_iff.mp hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hdn : 0 < d := by exact_mod_cast hd0
  refine ⟨⟨h, m, d, d * t, z, hr, hb, hC, bh, hu, hm', ⟨n,rfl⟩, hs,
    hdn, by positivity, ?_, hz0, hz'.le, ?_, ?_, ?_⟩⟩
  · have htb := (lt_div_iff₀ hb0).mp ht'
    nlinarith [mul_lt_mul_of_pos_left htb hd0]
  · have hdf := (div_lt_iff₀ hl).mp hd2
    nlinarith
  · nlinarith
  · exact lt_of_lt_of_le (by nlinarith : 2 < (d:ℝ) * h + 1) (add_one_le_exp _)

namespace Rates

variable {r : ℕ} {b C : ℝ} (p : Rates r b C)

def A := p.d * p.h

theorem hpos : 0 < p.h := by linarith [p.hb, p.hlow]

theorem Apos : 0 < p.A := mul_pos (Nat.cast_pos.mpr p.hd) p.hpos

theorem gap : p.B < p.A / b :=
  (lt_div_iff₀ (by linarith [p.hb])).mpr (by rw [mul_comm]; exact p.size)

theorem Agt : 1 < p.A :=
  lt_of_le_of_lt (by linarith [p.wide, p.hC]) (lt_trans
    (by nlinarith [p.hb, p.hB] : p.B < b * p.B) p.size)

end Rates

end BeyondBox.DivisorPoisson
