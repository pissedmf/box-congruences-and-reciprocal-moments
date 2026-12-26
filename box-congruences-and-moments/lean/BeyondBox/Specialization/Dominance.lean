module

public import BeyondBox.Specialization.Criterion

/-!
# Uniform control of the sampled integers by monic dominance
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {d D L H : ℕ} {f : ℤ[X]}

theorem remainder_bound (hf : f.Monic) (hd : f.natDegree = d+1)
    (hh : ∀ j < f.natDegree, (f.coeff j).natAbs ≤ H) {x : ℤ} (hx : 1 ≤ x) :
    |f.eval x - x^(d+1)| ≤ (f.natDegree : ℤ) * H * x^d := by
  rw [eval_eq_sum_range, sum_range_succ, hf.coeff_natDegree, one_mul,
    ← hd, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range f.natDegree, (H : ℤ) * x^d := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) _)]
      have he : |f.coeff j| ≤ (H : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hh j (mem_range.mp hj)
      have hj' := mem_range.mp hj
      exact mul_le_mul he (pow_le_pow_right₀ hx (by omega)) (by positivity) (by positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]

theorem controlled_value (hf : f.Monic) (hd : f.natDegree = d+1) (hd' : f.natDegree ≤ D)
    (hh : ∀ j < f.natDegree, (f.coeff j).natAbs ≤ H) (hs : D*H ≤ L)
    (hl : 4 ≤ L) {x : ℤ} (hx : 2*L ≤ x) (hx' : x ≤ 3*L) :
    (L : ℤ) ≤ f.eval x ∧ f.eval x ≤ (L : ℤ)^(2*D) := by
  have hx₀ : 1 ≤ x := by omega
  have he := remainder_bound hf hd hh hx₀
  have hr : (f.natDegree : ℤ) * H ≤ (L : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_right H hd').trans hs
  obtain ⟨hb,hc⟩ := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hr (by positivity)))
  rw [pow_succ] at hb hc
  refine ⟨?_,?_⟩
  · have ht := one_le_pow₀ (n := d) hx₀
    nlinarith
  · have hx₂ : x ≤ (L : ℤ)^2 := by nlinarith [show (4:ℤ) ≤ L by omega]
    have hx₃ : x + L ≤ (L : ℤ)^2 := by nlinarith [show (4:ℤ) ≤ L by omega]
    calc
      _ ≤ x^d * (x+L) := by nlinarith
      _ ≤ ((L : ℤ)^2)^d * (L : ℤ)^2 :=
        mul_le_mul (pow_le_pow_left₀ (by omega) hx₂ d) hx₃ (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← pow_succ, ← pow_mul]
        exact pow_le_pow_right₀ (by omega : 1 ≤ (L : ℤ)) (by omega)

theorem controlled (hf : f.Monic) (hd : 0 < f.natDegree) (hd' : f.natDegree ≤ D)
    (hh : ∀ j < f.natDegree, (f.coeff j).natAbs ≤ H) (hs : D*H ≤ L) (hl : 4 ≤ L) :
    ∀ i ∈ range L, L ≤ sample f (2*L) i ∧ sample f (2*L) i ≤ L^(2*D) := by
  intro i hi
  have hi' := mem_range.mp hi
  obtain ⟨a,b⟩ := controlled_value hf (show f.natDegree = f.natDegree - 1 + 1 by omega) hd'
    hh hs hl (x := 2*L+i) (by omega) (by omega)
  unfold sample
  have hn := Int.natAbs_of_nonneg ((by positivity : (0:ℤ) ≤ L).trans a)
  constructor
  · omega
  · rw [← hn] at b
    exact_mod_cast b

end BeyondBox.Specialization
