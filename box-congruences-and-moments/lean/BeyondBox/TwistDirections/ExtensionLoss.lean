module

public import BeyondBox.TwistDirections.Rows
public import BeyondBox.TwistDirections.Exceptional
public import Mathlib.Analysis.PSeries

/-!
# Power saving when extending the main densities to all square divisors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

def zetaThreeHalves := ∑' k : ℕ, (k:ℝ)^((-3:ℝ)/2)

variable {n : ℕ} {P V W : Type*} {T : Profiles n P} {J : Finset (Fin n)}
  {α η X C E z v M : ℝ} {K : ℕ} {G : Census T V J α η X C E}

def majorMass (T : Profiles n P) (J : Finset (Fin n)) (α η X : ℝ) :=
  ∑ p ∈ T.core J (4*α) η X, T.b p

theorem majorMass_nonneg : 0 ≤ majorMass T J α η X :=
  sum_nonneg fun p _ => T.major.nonneg p

private theorem rootCore_le (hz : z ∈ Set.Icc (0:ℝ) 1) {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) :
    rootCore z m k ≤ 1 / ((m:ℝ)*k^2) := by
  have hp : ∏ p ∈ (m*k).primeFactors, (1+1/(p:ℝ))⁻¹ ≤ 1 := by
    exact prod_le_one₀ (fun _ _ => by positivity) fun _ _ =>
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hz0 := hz.1
  unfold rootCore
  refine (mul_le_of_le_one_right (by positivity) hp).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hz.2)
    (sq_nonneg _)).trans_eq ?_
  field_simp

namespace Rows

/-- A polynomial upper bound for lifts at the additional modulus. -/
def Lifts (D : Rows G W v z K) (M : ℝ) : Prop :=
  ∀ p ∈ T.core J (4*α) η X, ∀ k : ℕ, 0 < k →
    (((D.table p).roots k).card:ℝ) ≤ M * T.b p * T.m p * (k:ℝ)^(lossExp η)

variable {D : Rows G W v z K}

theorem Lifts.retained (H : D.Lifts (X^(lossExp η))) (hη : 0 < η)
    (hkX : (K:ℝ) ≤ X) {p} (hp : p ∈ T.core J (4*α) η X) {k} (hk : k ∈ Icc 1 K) :
    (((D.table p).roots k).card:ℝ) ≤ (X^(lossExp η))^2 * T.b p * T.m p := by
  have hk' : (k:ℝ) ≤ X := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hkX
  have hm := Nat.cast_nonneg (α := ℝ) (T.m p)
  have hb := T.major.nonneg p
  have hx : 0 ≤ X := (Nat.cast_nonneg _).trans hk'
  refine (H p hp k (mem_Icc.mp hk).1).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hk' (by unfold lossExp; positivity : 0 ≤ lossExp η))
    (by positivity : 0 ≤ X^(lossExp η) * T.b p * T.m p)).trans_eq ?_
  ring

private theorem Lifts.tail_term (H : D.Lifts M) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hm : 1 ≤ M) (hη : η < 1) {p} (hp : p ∈ T.core J (4*α) η X)
    (k : ℕ) (hk : M^20 ≤ (k:ℝ)) :
    M^5 * (D.table p).mass z k ≤ M * T.b p * (k:ℝ)^((-3:ℝ)/2) := by
  have hm' : 0 < M := by linarith
  have hk1 : 1 ≤ (k:ℝ) := (one_le_pow₀ hm).trans hk
  have hk0 : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith)
  have hk' : 0 < (k:ℝ) := by positivity
  have hb := T.major.nonneg p
  have hp0 := T.mpos p
  have he : M^5 ≤ (k:ℝ)^((1:ℝ)/4) := by
    have h := Real.rpow_le_rpow (by positivity) hk (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul hm'.le] at h
    norm_num at h
    exact h
  have hf : M^5 * (k:ℝ)^(lossExp η) ≤ (k:ℝ)^((1:ℝ)/2) := by
    refine (mul_le_mul he
      (Real.rpow_le_rpow_of_exponent_le hk1 (by unfold lossExp; linarith : lossExp η ≤ 1/4))
      (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hk']
    norm_num
  have hρ : (D.table p).mass z k ≤ M * T.b p * (k:ℝ)^(lossExp η) / (k:ℝ)^2 := by
    unfold Roots.mass
    refine (mul_le_mul_of_nonneg_left (rootCore_le hz hp0 hk0) (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right (H p hp k hk0) (by positivity : 0 ≤
      1 / ((T.m p:ℝ)*(k:ℝ)^2))).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ M^5)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (k:ℝ)^2)]
  have hi : (k:ℝ)^((-3:ℝ)/2) * (k:ℝ)^2 = (k:ℝ)^((1:ℝ)/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hk']
    norm_num
  rw [mul_assoc (M*T.b p), hi]
  linarith [mul_le_mul_of_nonneg_left hf (mul_nonneg hm'.le hb)]

theorem Lifts.density_bound (H : D.Lifts M) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hm : 1 ≤ M) (hη : η < 1) (hk : M^20 < (K:ℝ)+1) :
    M^5 * D.densLoss ≤ M * majorMass T J α η X * zetaThreeHalves := by
  have hm0 : 0 < M := by linarith
  rw [densLoss, majorMass, mul_sum, mul_sum, sum_mul]
  apply sum_le_sum
  intro p hp
  have hl := D.density p hp
  let r := (D.table p).mass z
  let f := fun k => if K < k then r k else 0
  have hS : Summable f := Summable.of_nonneg_of_le
    (fun k => by unfold f; split <;> simp [r,hl.nonneg])
    (fun k => by unfold f; split <;> simp [r,hl.nonneg]) hl.summable
  have hT := (Real.summable_nat_rpow.mpr (by norm_num : (-3:ℝ)/2 < -1)).mul_left (M*T.b p)
  rw [densityTail,zetaThreeHalves, ← tsum_mul_left, ← tsum_mul_left]
  refine (hS.mul_left _).tsum_le_tsum ?_ hT
  intro k
  have hb := T.major.nonneg p
  by_cases h : K < k
  · simp only [f,ite_eq_left h]
    exact H.tail_term hz hm hη hp k (hk.le.trans (by exact_mod_cast Nat.succ_le_of_lt h))
  · simp only [f,ite_eq_right h,mul_zero]
    positivity

end Rows

end BeyondBox.TwistDirections
