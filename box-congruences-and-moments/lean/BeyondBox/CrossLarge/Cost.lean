module

public import BeyondBox.CrossOutput.Bounds
public import BeyondBox.CrossOutput.Divisibility
public import BeyondBox.CrossExceptional.Radical
public import BoxMoments.Pairing.Orient

/-!
# Uniform cost for labels and the radical estimate
-/

@[expose] public section

noncomputable section

open Filter Finset BeyondBox.CrossBase BeyondBox.CrossOutput OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.CrossLarge


def C (A B : ℤ) : ℝ := 8 * K A B

theorem C_one (A B : ℤ) : 1 ≤ C A B := by unfold C; linarith [one_le_K A B]

theorem C_pos (A B : ℤ) : 0 < C A B := zero_lt_one.trans_le (C_one A B)

structure Cost (A B : ℤ) (t D : ℝ) : Prop where
  one : 1 ≤ D
  div : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ (C A B * t^1000)^3 → (n.divisors.card : ℝ) ≤ D
  box : CrossExceptional.Box A B t (C A B) D
  total : 4 * C A B ^ 2 * D ^ 3 ≤ t

variable {A B : ℤ} {P : ℕ} {s : Scale} {D : ℝ} {y : Entry}

theorem cost_eventually (hd : 4*A^3 + 27*B^2 ≠ 0) (M : TwistLong.Presentation A B)
    (v : TruncatedHeightInequality) :
    ∀ᶠ t : ℝ in atTop, ∃ D, Cost A B t D := by
  let ε := (1 : ℝ) / (16 * 3003)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨F,_,hf⟩ := BoxMoments.Pairing.divisor_subpower he
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (C A B),
    (tendsto_rpow_atTop (show 0 < (1:ℝ)/16 by norm_num)).eventually (eventually_ge_atTop F),
    (tendsto_rpow_atTop (show 0 < (5:ℝ)/8 by norm_num)).eventually
      (eventually_ge_atTop (4 * C A B^2)),
    CrossExceptional.box_eventually hd M v (C_pos A B) (show 0 < (1:ℝ)/8 by norm_num)]
    with t ht hC hF hc hb
  have ht' := zero_lt_one.trans_le ht
  refine ⟨t^((1:ℝ)/8), Real.one_le_rpow ht (by norm_num), ?_, hb, ?_⟩
  · intro n hn h
    have h' : (n:ℝ) ≤ t ^ 3003 := by
      refine h.trans ((pow_le_pow_left₀ (mul_nonneg (C_pos A B).le (by positivity))
        (mul_le_mul_of_nonneg_right hC (pow_nonneg ht'.le 1000)) 3).trans_eq ?_)
      rw [← pow_succ', ← pow_mul]
    refine (hf n hn).trans ((mul_le_mul hF (Real.rpow_le_rpow (by positivity) h' he.le)
      (by positivity) (by positivity)).trans_eq ?_)
    rw [← Real.rpow_natCast_mul ht'.le, ← Real.rpow_add ht']
    congr 1
    unfold ε
    norm_num
  · refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (t^((1:ℝ)/8))^3)).trans_eq ?_
    rw [← Real.rpow_mul_natCast ht'.le, ← Real.rpow_add ht']
    norm_num

abbrev Ready (A B : ℤ) := Valid A B (K A B)

theorem coord_upper (h : Ready A B P s y) :
    (y.2.1:ℝ) ≤ C A B * s.H ∧ (b y.1 y.2:ℝ) ≤ C A B * s.H := by
  have hh := H_pos s
  have hk := one_le_K A B
  unfold C
  constructor
  · refine h.2.alt.le.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hh.le
  · exact (b_upper h.1 h.2.toInBox).trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)

theorem G_le (h : Ready A B P s y) : (G A B y.1 y.2:ℝ) ≤ (C A B * s.H)^3 := by
  refine (G_upper h.1 h.2.toInBox).trans ?_
  rw [C, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (pow_nonneg (K_pos A B).le _)) (pow_nonneg (H_pos s).le _)

end BeyondBox.CrossLarge
