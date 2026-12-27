module

public import BeyondBox.TwistLogTest.Euler
public import BeyondBox.TwistLogTest.Markov
public import Mathlib.NumberTheory.Chebyshev

/-!
# From the finite Euler product to odd squarefree integers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest


private lemma multiple_count {p : ℕ} (hp : 0 < p) (Y : ℕ) :
    (Y:ℝ)/p ≤ ((Icc 1 Y).filter (p ∣ ·)).card + (1:ℝ) := by
  have hsub : (Icc 1 (Y/p)).image (p * ·) ⊆ (Icc 1 Y).filter (p ∣ ·) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    obtain ⟨hk0,hk'⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hk0,
      (Nat.mul_le_mul_left p hk').trans (Nat.mul_div_le _ _)⟩,dvd_mul_right _ _⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hp.ne' h)] at hc
  have hc' : Y/p ≤ ((Icc 1 Y).filter (p ∣ ·)).card := by simpa using hc
  rw [div_le_iff₀ (by exact_mod_cast hp : 0 < (p:ℝ))]
  exact_mod_cast (Nat.lt_div_mul_add (a := Y) hp).le.trans
    (by rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right p hc') _)

/-- Double counting the prime divisors of each integer, with Chebyshev's upper
bound on theta for the endpoint errors. -/
theorem prime_log_sum {Y : ℕ} (hy : 0 < Y) {s : Finset ℕ} (hs : s ⊆ Nat.primesLE Y) :
    ∑ p ∈ s, Real.log p / p ≤ Real.log Y + Real.log 4 := by
  let A := Icc 1 Y
  let f := fun p m : ℕ => if p ∣ m then Real.log p else 0
  have h1 (p) (hp : p ∈ s) :
      Y * (Real.log p / p) ≤ (∑ m ∈ A, f p m) + Real.log p := by
    have h := (Nat.mem_primesLE.mp (hs hp)).2
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast h.one_le)
    unfold f A
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hh := mul_le_mul_of_nonneg_right (multiple_count h.pos Y) hlog
    rw [← mul_div_assoc,mul_div_right_comm]
    simpa only [add_mul,one_mul] using hh
  have h2 (m) (hm : m ∈ A) : (∑ p ∈ s, f p m) ≤ Real.log Y := by
    obtain ⟨hm0,hmy⟩ := mem_Icc.mp hm
    have hsub : s.filter (· ∣ m) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hp',hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primesLE.mp (hs hp')).2,hd,Nat.ne_of_gt hm0⟩
    have hh (p) (hp : p ∈ m.primeFactors) : (1:ℝ) ≤ p :=
      by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le
    unfold f
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => Real.log_nonneg (hh p hp))).trans ?_
    rw [← Real.log_prod (f := fun p : ℕ => (p:ℝ))
      (fun p hp => (zero_lt_one.trans_le (hh p hp)).ne')]
    refine Real.log_le_log (prod_pos fun p hp => zero_lt_one.trans_le (hh p hp)) ?_
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)).trans hmy
  have h3 : (∑ p ∈ s, Real.log p) ≤ Real.log 4 * Y := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Y))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
  refine le_of_mul_le_mul_left ?_ (by exact_mod_cast hy : (0:ℝ) < Y)
  rw [mul_sum,mul_add]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib,sum_comm]
  have h4 := sum_le_sum h2
  simp only [sum_const,nsmul_eq_mul,show A.card = Y by simp [A]] at h4
  linarith

theorem truncated_split_product {W y : ℕ} (hW : SmallMod W) (hy : 256 ≤ W*y) :
    (Real.log (y+1:ℕ)/W)^4 / 4 ≤
      ∑ T ∈ (largeSplit (W*y)).powerset with (∏ i ∈ T, ((i:ℕ):ℝ)) ≤ (↑(W*y):ℝ)^10,
        ∏ p ∈ T, splitWeight p := by
  let Y := W*y
  let s := largeSplit Y
  have hy' : 1 < (Y:ℝ) := by exact_mod_cast (show 1 < W*y by omega)
  have hs : s ⊆ Nat.primesLE Y := fun _ h => Nat.mem_primesLE.mpr
    ⟨(mem_Icc.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have hpr : ∀ p ∈ s, p.Prime ∧ 2 < p := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,by have := (mem_Icc.mp (mem_filter.mp hp).1).1; omega⟩
  have hw : ∀ p ∈ s, 0 ≤ splitWeight p := fun p hp =>
    splitWeight_nonneg (hpr p hp).1 (hpr p hp).2
  have hu (p) (hp : p ∈ s) :
      splitWeight p * Real.log p / (1+splitWeight p) ≤ 4*(Real.log p/p) := by
    obtain ⟨h1,h2⟩ := hpr p hp
    have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast h1.one_le)
    refine (div_le_self (mul_nonneg (hw p hp) hl) (by linarith [hw p hp])).trans ?_
    exact (mul_le_mul_of_nonneg_right (splitWeight_bounds h1 h2).2 hl).trans_eq (by ring)
  have hb : 4*Real.log 4 ≤ Real.log Y := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 4^4)
      (show (4:ℝ)^4 ≤ Y by exact_mod_cast hy)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hc : 1 < (Y:ℝ)^10 := one_lt_pow₀ hy' (by decide)
  refine le_trans ?_ (weight_markov (s := s) (fun p hp => (hpr p hp).1.pos) hw hc ?_)
  · linarith [split_product_lower hW y]
  · refine (sum_le_sum hu).trans ?_
    rw [← mul_sum,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [prime_log_sum (by unfold Y; omega) hs]


/-- The squarefree Euler sum from the independent logarithm test.
The cutoff is exactly the tenth power of the prime cutoff. -/
theorem odd_squarefree_sum {W y : ℕ} (hW : SmallMod W) (hy : 256 ≤ W*y) :
    (Real.log (y+1:ℕ)/W)^4 / 4 ≤
      ∑ m ∈ Icc 1 ((W*y)^10) with ¬2 ∣ m ∧ Squarefree m,
        ∏ p ∈ m.primeFactors, splitWeight p := by
  let M := (W*y)^10
  let f (T : Finset ℕ) := ∏ p ∈ T, p
  let A := (largeSplit (W*y)).powerset.filter
    fun T => (∏ i ∈ T, ((i:ℕ):ℝ)) ≤ (↑(W*y):ℝ)^10
  let B := (Icc 1 M).filter fun m => ¬2 ∣ m ∧ Squarefree m
  have hA {T : Finset ℕ} (hT : T ∈ A) : (f T).primeFactors = T :=
    Nat.primeFactors_prod fun _ h =>
      (mem_filter.mp (mem_powerset.mp (mem_filter.mp hT).1 h)).2
  have hi : Set.InjOn f (A : Set (Finset ℕ)) := fun T hT U hU he =>
    (hA hT).symm.trans ((congrArg Nat.primeFactors he).trans (hA hU))
  have hsub : A.image f ⊆ B := by
    intro m hm
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hm
    have hsf := Nat.squarefree_prod_primeFactors (f T)
    rw [hA hT] at hsf
    have hpos : 0 < f T := Nat.pos_of_ne_zero hsf.ne_zero
    have hle : f T ≤ M := by
      unfold f M
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_prod,Nat.cast_pow]
      exact (mem_filter.mp hT).2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hle⟩,?_,hsf⟩
    intro hd
    have h2 : 2 ∈ (f T).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hpos.ne'⟩
    rw [hA hT] at h2
    have := (mem_Icc.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hT).1 h2)).1).1
    omega
  refine (truncated_split_product hW hy).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_image hi]
    refine sum_le_sum fun T hT => ?_
    rw [hA hT]
  · intro m hm _
    obtain ⟨_,hn,_⟩ := mem_filter.mp hm
    refine prod_nonneg fun p hp => ?_
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hne : p ≠ 2 := by rintro rfl; exact hn hd
    exact splitWeight_nonneg hpr (lt_of_le_of_ne hpr.two_le hne.symm)

end BeyondBox.TwistLogTest
