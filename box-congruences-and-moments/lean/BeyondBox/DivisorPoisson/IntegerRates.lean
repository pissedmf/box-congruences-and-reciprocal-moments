module

public import BeyondBox.DivisorPoisson.Rates
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Choosing integral block lengths for the continuous Poisson process
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real

/-- Multiplying the count threshold and rounding the corresponding
block length up costs less than the fixed entropy gap. -/
theorem integral_rate {r : ℕ} {b : ℝ} (hr : 0 < r) (hb : 1 < b)
    (hb' : b < log (↑(r+1:ℕ))) :
    ∃ (p : Rates r b 0) (B : ℕ), p.B = B := by
  obtain ⟨p⟩ := rates_nonempty hr hb hb' (C := 0) le_rfl
  have hgap := sub_pos.mpr p.size
  obtain ⟨n,hn⟩ := exists_nat_gt (b / (p.d * p.h - b*p.B))
  have hb0 : 0 < b := by linarith
  have hn0 : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hn' : 1 ≤ n := by exact_mod_cast hn0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  let B := ⌈(n:ℝ)*p.B⌉₊
  have hB : n * p.B ≤ (B:ℝ) := Nat.le_ceil _
  have hB' : (B:ℝ) < n * p.B + 1 := Nat.ceil_lt_add_one (mul_nonneg hn0.le p.hB.le)
  have hlo : (B:ℝ) - 0 ≥ n*(p.B-0) := by linarith
  have hw : 1 ≤ (B:ℝ)-0 :=
    le_trans p.wide ((le_mul_of_one_le_left (zero_le_one.trans p.wide) hn1).trans hlo)
  have hd : 0 < n * p.d := Nat.mul_pos hn' p.hd
  have hl : ((B:ℝ)-0) * (p.z-1) - (↑(n*p.d:ℕ) : ℝ) * log p.z ≤ -2 * (p.m + 24 : ℝ) := by
    rw [Nat.cast_mul]
    have h1 := mul_le_mul_of_nonpos_right hlo (sub_nonpos.mpr p.hz')
    have h2 := mul_le_mul_of_nonneg_left p.low hn0.le
    nlinarith [Nat.cast_nonneg (α := ℝ) p.m]
  have hs : b * (B:ℝ) < (↑(n*p.d:ℕ) : ℝ) * p.h := by
    rw [Nat.cast_mul]
    nlinarith [(div_lt_iff₀ hgap).mp hn, mul_lt_mul_of_pos_left hB' hb0]
  have ht : 2 < exp ((↑(n*p.d:ℕ) : ℝ) * p.h) := by
    rw [Nat.cast_mul,mul_assoc]
    exact p.sep.trans_le (exp_le_exp.mpr (le_mul_of_one_le_left p.Apos.le hn1))
  exact ⟨⟨p.h,p.m,n*p.d,B,p.z,p.hr,p.hb,p.hC,p.hlow,p.hhigh,p.hm,p.even,p.small,
    hd,by linarith,hs,p.hz,p.hz',hl,hw,ht⟩,B,rfl⟩

end BeyondBox.DivisorPoisson
