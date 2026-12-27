module

public import BeyondBox.TwistPlanar.Euler
public import BeyondBox.TwistFrames.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Euler tail and the cost of content inversion
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.TwistFrames BeyondBox.TwistDirections
open scoped Classical

namespace BeyondBox.TwistPlanar

private theorem partial_bound {u N M : ℕ} (hu : 0 < u) (hN : 0 < N) (hm : N ≤ M) :
    |(∑ e ∈ range (M+1), term u e) - ∑ e ∈ range (N+1), term u e| ≤
      (u:ℝ)^2 * (1/(N:ℝ) - 1/(M:ℝ)) := by
  induction M, hm using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    have hM : 0 < (M:ℝ) := by exact_mod_cast (hN.trans_le h)
    have hi : 1 / ((M+1:ℕ):ℝ)^2 ≤ 1/(M:ℝ) - 1/((M+1:ℕ):ℝ) := by
      push_cast
      field_simp
      linarith
    rw [sum_range_succ, add_sub_right_comm]
    have hj := (term_abs hu (M+1)).trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
    exact (abs_add_le _ _).trans ((add_le_add ih hj).trans_eq (by ring))

theorem density_tail {u N : ℕ} (hu : 0 < u) (hN : 0 < N) :
    |primFactor u - ∑ e ∈ Icc 1 N, term u e| ≤ (u:ℝ)^2 * (1/(N:ℝ)) := by
  have hs : (∑ e ∈ Icc 1 N, term u e) = ∑ e ∈ range (N+1), term u e := by
    apply sum_subset (fun e he => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp he).2))
    intro e he h
    rw [mem_range] at he
    rw [mem_Icc] at h
    simp [show e = 0 by omega, term]
  have he : primFactor u = ∑' e, term u e := (density_formula hu).symm
  rw [hs, he]
  have ht := ((term_summable hu).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).sub_const (∑ e ∈ range (N+1), term u e)
  refine le_of_tendsto ht.abs ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  exact (partial_bound hu hN hM).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _))

theorem normalized_tail {u N : ℕ} (hu : 0 < u) {U V : ℝ} (hU : 0 < U) (hV : 0 ≤ V)
    (hUN : U ≤ (N:ℝ)) :
    |U^2 * V / (u:ℝ)^2 * (∑ e ∈ Icc 1 N, term u e) -
      U^2 * V / (u:ℝ)^2 * primFactor u| ≤ U * V := by
  have hN : 0 < N := by exact_mod_cast hU.trans_le hUN
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ U^2 * V / (u:ℝ)^2),
    abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (density_tail hu hN) (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), ← mul_div_assoc, mul_one,
    div_le_iff₀ (by positivity)]
  exact (show U^2 * V = U * V * U by ring).trans_le
    (mul_le_mul_of_nonneg_left hUN (by positivity))

private theorem absorb (C D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, C + D * Real.log X ≤ X^ε := by
  have hl := ((isLittleO_log_rpow_atTop hε).const_mul_left D).bound
    (show 0 < (1/2:ℝ) by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ), hl,
    (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop (2*C))] with X hX h h'
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hX ε)] at h
  linarith [(le_abs_self (D * Real.log X)).trans h]

private theorem cost_sum {η U : ℝ} (hη : 0 < η) (hU : 0 < U) (N : ℕ) :
    (∑ e ∈ Icc 1 N, 20 * (1 + 2 * (U/(e:ℝ)/η))) ≤
      20 * ((N:ℝ) + 2 * (U/η) * (1 + Real.log N)) := by
  have hi (e : ℕ) : 2 * (U/(e:ℝ)/η) = 2 * (U/η) * (e:ℝ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  have hh := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  simp only [hi, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, mul_one]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hh (by positivity)) _) (by norm_num)

/-- A harmonic cost and a fixed Euler tail fit the short-branch allowance
uniformly for all the dilations under consideration. -/
theorem cost_eventually {η : ℝ} (hη : 0 < η) (hη' : η < 1) (V : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ U : ℝ, 0 < U → U ≤ X → ∀ N : ℕ, 0 < N →
      (N:ℝ) ≤ U/η + 1 →
      (∑ e ∈ Icc 1 N, 20 * (1 + 2 * (U/(e:ℝ)/η))) + U * V ≤ X^(lossExp η) * (1+U) := by
  have hε : 0 < lossExp η := by unfold lossExp; positivity
  let C := 60 / η + 40 / η * Real.log (2/η) + V
  filter_upwards [eventually_ge_atTop (1:ℝ), absorb C (40/η) hε,
    (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop 20)] with X hX hc h20
  intro U hU hu N hN hn
  have hx : 0 < X := by linarith
  have hl : Real.log N ≤ Real.log (2/η) + Real.log X := by
    rw [← Real.log_mul (by positivity) hx.ne']
    apply Real.log_le_log (by positivity)
    apply hn.trans
    field_simp
    linarith
  refine (add_le_add_left (cost_sum hη hU N) (U*V)).trans ?_
  calc
    _ ≤ 20 * (U/η + 1 + 2 * (U/η) *
        (1 + (Real.log (2/η) + Real.log X))) + U * V := by gcongr
    _ = 20 + U * (C + 40/η * Real.log X) := by unfold C; ring
    _ ≤ X^(lossExp η) + U * X^(lossExp η) :=
      add_le_add h20 (mul_le_mul_of_nonneg_left hc hU.le)
    _ = _ := by ring

end BeyondBox.TwistPlanar
