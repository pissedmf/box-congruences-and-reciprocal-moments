module

public import BeyondBox.BilliardLaw.SieveMass

/-!
# Upper sieve weights and diagonalization
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem mu_sum (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
  rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
  by_cases h : n = 1
  · simp [h]
  · rw [ArithmeticFunction.one_apply_ne h, ite_eq_right h, Int.cast_zero]

private theorem mu_interval {N w v : ℕ} (hw : w ∈ Icc 1 N) (hv : v ∈ Icc 1 N) :
    ∑ d ∈ (Icc 1 N).filter (fun d => w ∣ d ∧ d ∣ v), (μ (v / d) : ℝ) =
      if v = w then 1 else 0 := by
  obtain ⟨hv₀,hv₁⟩ := mem_Icc.mp hv
  have hw₀ : 0 < w := (mem_Icc.mp hw).1
  by_cases h : w ∣ v
  · have hq := Nat.div_pos (Nat.le_of_dvd hv₀ h) hw₀
    have he : v / w = 1 ↔ v = w := by
      constructor
      · intro h'
        simpa [h'] using (Nat.mul_div_cancel' h).symm
      · rintro rfl
        exact Nat.div_self hw₀
    simp only [← he]
    rw [← mu_sum]
    refine sum_bij (fun d _ => v / d) ?_ ?_ ?_ (by intro _ _; rfl)
    · intro d hd
      obtain ⟨_,hwd,hdv⟩ := mem_filter.mp hd
      exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_div_iff_left hv₀ hdv h).mpr hwd, hq.ne'⟩
    · intro d hd e he' hde
      have hdv := (mem_filter.mp hd).2.2
      have hev := (mem_filter.mp he').2.2
      simpa only [Nat.div_div_self hdv (show 0 < v from hv₀).ne', Nat.div_div_self hev (show 0 < v from hv₀).ne'] using
        congrArg (v / ·) hde
    · intro a ha
      have ha' := (Nat.mem_divisors.mp ha).1
      have hav := dvd_trans ha' (Nat.div_dvd_of_dvd h)
      have ha₀ := Nat.pos_of_dvd_of_pos hav hv₀
      have ha₁ := Nat.div_pos (Nat.le_of_dvd hv₀ hav) ha₀
      refine ⟨v / a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha₁, (Nat.div_le_self _ _).trans hv₁⟩,
        ?_, Nat.div_dvd_of_dvd hav⟩, Nat.div_div_self hav (show 0 < v from hv₀).ne'⟩
      rw [Nat.dvd_div_iff_mul_dvd hav, mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd h).mp ha'
  · have hempty : (Icc 1 N).filter (fun d => w ∣ d ∧ d ∣ v) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      exact h (dvd_trans (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2)
    rw [hempty, sum_empty, ite_eq_right (show v ≠ w from fun h' => h (h' ▸ dvd_refl _))]

def rawWeight (N d : ℕ) : ℝ :=
  ∑ v ∈ Icc 1 N, if d ∣ v then (μ (v / d) : ℝ) * ((μ v : ℝ) / v) else 0

def sieveWeight (N d : ℕ) : ℝ := d * rawWeight N d

theorem weight_one (N : ℕ) : sieveWeight N 1 = sieveMass N := by
  simp only [sieveWeight, rawWeight, Nat.cast_one, one_mul, one_dvd, ite_true, Nat.div_one,
    sieveMass, ← mul_div_assoc, sq]

theorem weight_abs (N d : ℕ) : |sieveWeight N d| ≤ d * sieveMass N := by
  rw [sieveWeight, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  unfold sieveMass rawWeight
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  split
  · rw [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ v by positivity)]
    have hm : |(μ (v / d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hs : |(μ v : ℝ)| = (μ v : ℝ) ^ 2 := by
      rcases moebius_eq_or v with h|h|h <;> norm_num [h]
    rw [hs]
    exact mul_le_of_le_one_left (by positivity) hm
  · rw [abs_zero]
    positivity

theorem weight_inverse {N w : ℕ} (hw : w ∈ Icc 1 N) :
    ∑ d ∈ (Icc 1 N).filter (w ∣ ·), rawWeight N d = (μ w : ℝ) / w := by
  unfold rawWeight
  rw [sum_comm]
  have hf (v : ℕ) (hv : v ∈ Icc 1 N) :
      (∑ d ∈ (Icc 1 N).filter (w ∣ ·),
        if d ∣ v then (μ (v / d) : ℝ) * ((μ v : ℝ) / v) else 0) =
        if v = w then (μ v : ℝ) / v else 0 := by
    rw [← sum_filter, filter_filter, ← sum_mul, mu_interval hw hv]
    split <;> simp
  rw [sum_congr rfl hf]
  simp [hw]

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def weightPairs (N : ℕ) := (Icc 1 N) ×ˢ (Icc 1 N)

def pairWeight (N : ℕ) (p : ℕ × ℕ) := sieveWeight N p.1 * sieveWeight N p.2

def period (p : ℕ × ℕ) := Nat.lcm p.1 p.2

theorem period_bounds {N : ℕ} {p : ℕ × ℕ} (h : p ∈ weightPairs N) :
    0 < period p ∧ period p ≤ N ^ 2 := by
  obtain ⟨hd,he⟩ := mem_product.mp h
  obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
  obtain ⟨he₀,he₁⟩ := mem_Icc.mp he
  exact ⟨Nat.lcm_pos hd₀ he₀, (Nat.lcm_le_mul hd₀ he₀).trans (by rw [sq]; gcongr)⟩

private theorem weight_expansion {N : ℕ} {p : ℕ × ℕ} (h : p ∈ weightPairs N) :
    pairWeight N p / period p =
      ∑ w ∈ Icc 1 N, (Nat.totient w : ℝ) *
        ((if w ∣ p.1 then rawWeight N p.1 else 0) *
          (if w ∣ p.2 then rawWeight N p.2 else 0)) := by
  obtain ⟨hd,he⟩ := mem_product.mp h
  obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
  obtain ⟨he₀,he₁⟩ := mem_Icc.mp he
  have hg := Nat.gcd_pos_of_pos_left p.2 hd₀
  have hF : (Icc 1 N).filter (fun w => w ∣ p.1 ∧ w ∣ p.2) =
      (Nat.gcd p.1 p.2).divisors := by
    ext w
    rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, and_iff_left hg.ne']
    exact and_iff_right_of_imp fun h' => mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h'.1 hd₀, (Nat.le_of_dvd hd₀ h'.1).trans hd₁⟩
  have hL : (0 : ℝ) < period p := by exact_mod_cast (period_bounds h).1
  have hid : (Nat.gcd p.1 p.2 : ℝ) * period p = (p.1 : ℝ) * p.2 := by
    exact_mod_cast Nat.gcd_mul_lcm p.1 p.2
  calc
    _ = (Nat.gcd p.1 p.2 : ℝ) * (rawWeight N p.1 * rawWeight N p.2) := by
      unfold pairWeight sieveWeight
      rw [div_eq_iff hL.ne', mul_mul_mul_comm, ← hid]
      ring
    _ = (∑ w ∈ (Icc 1 N).filter (fun w => w ∣ p.1 ∧ w ∣ p.2), (Nat.totient w : ℝ)) *
          (rawWeight N p.1 * rawWeight N p.2) := by
      rw [hF, ← Nat.cast_sum, Nat.sum_totient]
    _ = _ := by
      rw [sum_mul, sum_filter]
      exact sum_congr rfl fun w _ => by split_ifs <;> simp_all only [mul_zero, zero_mul] <;> tauto

theorem quadratic_le (N : ℕ) :
    ∑ p ∈ weightPairs N, pairWeight N p / period p ≤ sieveMass N := by
  rw [sum_congr rfl (fun p hp => weight_expansion hp), sum_comm]
  refine sum_le_sum fun w hw => ?_
  rw [← mul_sum, weightPairs, sum_product]
  simp_rw [← mul_sum, ← sum_mul, ← sum_filter, weight_inverse hw]
  have hw₀ : (0 : ℝ) < w := by exact_mod_cast (show 0 < w from (mem_Icc.mp hw).1)
  calc
    _ ≤ (w : ℝ) * ((μ w : ℝ) / w * ((μ w : ℝ) / w)) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le w) (mul_self_nonneg _)
    _ = _ := by field_simp

theorem quadratic_nonneg (N : ℕ) :
    0 ≤ ∑ p ∈ weightPairs N, pairWeight N p / period p := by
  rw [sum_congr rfl (fun p hp => weight_expansion hp), sum_comm]
  refine sum_nonneg fun w hw => ?_
  rw [← mul_sum, weightPairs, sum_product]
  simp_rw [← mul_sum, ← sum_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

end BeyondBox.BilliardLaw
