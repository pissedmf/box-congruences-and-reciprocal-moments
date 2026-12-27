module

public import BeyondBox.CrossModuli.Unit

/-!
# The complementary product is prime to the linear difference
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossModuli

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open BeyondBox.TwistCensus BeyondBox.CrossBase

variable {A B : ℤ} (hd : 4*A^3 + 27*B^2 ≠ 0)

variable {L : ℕ} {x : Choice A B} {r : Root} {z : ℤ}
  (hL : Large A B L) (h : Eligible L x) (hr : r ∈ seeds x)

def complement (x : Choice A B) (i : Label A B) :=
  ∏ j ∈ univ.erase i, x (some j)

theorem combine_part (x : Choice A B) (i : Label A B) :
    x (some i) * complement x i = modulus x :=
  mul_prod_erase univ (fun j => x (some j)) (mem_univ i)

include hd hL h hr in
theorem complement_coprime (hz : binary A B z 1 = 0) {i : Label A B} {b : I A B}
    (hb : vec b = (z,1)) (hi : label A B i = index A B b) :
    IsCoprime ((complement x i:ℤ)^2) (z-r.2) := by
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  apply Nat.coprime_of_dvd'
  intro p hp hp₁ hp₂
  obtain ⟨j,hj,hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp₁
  have hpf := Nat.mem_primeFactors.mpr ⟨hp,hpj,(h.rough _).pos.ne'⟩
  have he := assigned_at hd hL h hr hz hb hpf (Int.natCast_dvd.mpr hp₂)
  exact ((mem_erase.mp hj).1 (label_injective A B (he.trans hi.symm))).elim

theorem complement_large (s : Scale) (ht : 1 < s.t) (hq : s.R ≤ (modulus x:ℝ))
    (i : Label A B) (hi : (x (some i):ℝ) ≤ s.R^(0.55:ℝ)) :
    ⌊s.t^400⌋ < (complement x i:ℤ)^2 := by
  have ht0 := zero_lt_one.trans ht
  have hR : 1 < s.R := (one_lt_pow₀ ht (by decide : 500 ≠ 0)).trans_le s.r
  have hR0 := zero_lt_one.trans hR
  have he : s.t^400 ≤ s.R^(0.8:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) s.r (by norm_num : (0:ℝ) ≤ 0.8))
    rw [← Real.rpow_natCast_mul ht0.le]
    norm_num
  apply Int.floor_lt.mpr
  push_cast
  by_contra! hh
  have hk := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2)
    (hh.trans he) (sq_nonneg _) (by positivity)
  rw [← mul_pow,← Nat.cast_mul,combine_part,← Real.rpow_mul_natCast hR0.le,
    ← Real.rpow_add hR0] at hk
  have ha := (pow_le_pow_left₀ hR0.le hq 2).trans hk
  exact ha.not_gt (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hR (by norm_num))

include hd hL h hr in
theorem balanced (s : Scale) (ht : 1 < s.t) (hq : s.R ≤ (modulus x:ℝ))
    (hb : 2 ≤ factorCount A B → ∀ i, (x (some i):ℝ) ≤ s.R^(0.55:ℝ)) :
    Balanced A B r.2 (modulus x) ⌊s.t^400⌋ := by
  intro z hz
  obtain ⟨hn,i,b,hh,hi⟩ := rational_label hd hz
  have hdv : complement x i ∣ modulus x := ⟨x (some i),
    (combine_part x i).symm.trans (mul_comm ..)⟩
  exact ⟨complement x i,pow_dvd_pow_of_dvd (by exact_mod_cast hdv) _,
    complement_coprime hd hL h hr hz hh hi, complement_large s ht hq i (hb hn i)⟩

end BeyondBox.CrossModuli
