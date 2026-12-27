module

public import BeyondBox.TwistDirections.Linear
public import BeyondBox.TwistDirections.Exponents

/-!
# Lattice minima on rational branch directions
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistDirections

namespace Profiles

variable {n : ℕ} {P : Type*} {J : Finset (Fin n)} {L α η X lam : ℝ}
  (T : Profiles n P) {p : P}

theorem log_modulus (hX : 1 < X) (p : P) :
    Real.log (T.m p) = Real.log (T.bad p) + total (exponents T.good X p) * Real.log X := by
  have hi : ∀ i, (T.good p i : ℝ) ≠ 0 := fun i => by exact_mod_cast (T.pos p i).ne'
  have hb : (T.bad p : ℝ) ≠ 0 := by exact_mod_cast (T.badpos p).ne'
  rw [m, modulus, Nat.cast_mul, Nat.cast_prod, Real.log_mul hb
    (prod_ne_zero_iff.mpr (fun i _ => hi i)), Real.log_prod (fun i _ => hi i)]
  unfold total exponents
  rw [← sum_div, div_mul_cancel₀ _ (Real.log_pos hX).ne']

theorem modulus_le (hX : 1 < X) (hη : 0 < η) (hp : p ∈ T.core J (4*α) η X) :
    (T.m p : ℝ) ≤ X^(cutoffExp α η) := by
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos hX
  obtain ⟨⟨⟨_,h⟩,_⟩,hb⟩ := (T.mem _ _ _ _ X hX p).mp hp
  have hl := Real.log_le_log (show (0:ℝ) < T.bad p by exact_mod_cast T.badpos p) hb
  rw [Real.log_rpow hx] at hl
  have hm : 0 < (T.m p:ℝ) := by exact_mod_cast T.mpos p
  rw [← Real.log_le_log_iff hm (by positivity), T.log_modulus hX p, Real.log_rpow hx]
  unfold cutoffExp
  linarith [mul_le_mul_of_nonneg_right h hlog.le, mul_pos hη hlog]

theorem U_le (hX : 1 < X) (hη : 0 < η) (hp : p ∈ T.core J (4*α) η X) :
    T.dilation X p ≤ X^(windowExp α η) := by
  have hx : 0 < X := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left (T.modulus_le hX hη hp)
    (Real.sqrt_nonneg X)).trans_eq ?_⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, ← Real.rpow_mul_natCast hx.le]
  congr 1
  unfold windowExp
  push_cast
  ring

theorem linear_factor_le (hX : 1 < X) (hp : p ∈ T.core J L η X) {i : Fin n} (hi : i ∈ J) :
    (T.good p i:ℝ)^2 ≤ T.dilation X p * X^(-η) := by
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos hX
  have hu := T.dilation_pos hx p
  have hm := T.pos p i
  have hb := Real.log_nonneg (show 1 ≤ (T.bad p:ℝ) by exact_mod_cast Nat.succ_le_of_lt (T.badpos p))
  have h := ((T.mem _ _ _ _ X hX p).mp hp).1.2 i hi
  change 2 * (Real.log (T.good p i) / Real.log X) ≤ _ at h
  rw [← mul_div_assoc, div_le_iff₀ hlog] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hu.ne'
    (by positivity), Real.log_pow, T.log_dilation hX p, Real.log_rpow hx]
  push_cast
  linarith

/-- Every good prime power assigned outside the vanishing linear factor
forces its square into the content of a shortest vector. -/
def Exceptional (J : Finset (Fin n)) (p : P) (lam : ℝ) : Prop :=
  ∃ i ∈ J, (T.m p:ℝ)^2 ≤ lam * ((T.bad p:ℝ) * T.good p i)^2

theorem exceptional_le (hX : 1 < X) (hp : p ∈ T.core J L η X)
    (hLam : 0 < lam) (h : T.Exceptional J p lam) :
    T.dilation X p / lam ≤ X^(faceExp η) * Real.sqrt X / T.m p := by
  obtain ⟨i,hi,hm⟩ := h
  have hx : 0 < X := by linarith
  have hu := T.dilation_pos hx p
  have hmp : 0 < (T.m p:ℝ) := by exact_mod_cast T.mpos p
  have hb := ((T.mem _ _ _ _ X hX p).mp hp).2
  have he : ((T.bad p:ℝ) * T.good p i)^2 ≤ X^(faceExp η) * T.dilation X p := by
    rw [mul_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hb 2)
      (T.linear_factor_le hX hp hi) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    unfold faceExp
    rw [mul_comm (2:ℝ) (η/20),sub_eq_add_neg, Real.rpow_add hx, ← Real.rpow_mul_natCast hx.le]
    push_cast
    ring
  rw [div_le_div_iff₀ hLam hmp]
  apply le_of_mul_le_mul_right _ hmp
  calc
    _ = T.dilation X p * (T.m p:ℝ)^2 := by ring
    _ ≤ T.dilation X p * (lam * (X^(faceExp η) * T.dilation X p)) :=
      mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left he hLam.le)) hu.le
    _ = _ := by
      linear_combination lam * X^(faceExp η) * T.dilation_sq hx p

end Profiles

end BeyondBox.TwistDirections
