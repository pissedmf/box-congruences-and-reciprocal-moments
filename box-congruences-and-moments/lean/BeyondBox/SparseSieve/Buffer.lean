module

public import BeyondBox.SparseSieve.Powers
public import BeyondBox.MultiplierMoment.Subpower

/-!
# A divisor estimate uniform at the continued-fraction buffer
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter MultiplierMoment BeyondBox.Pairs

/-- At scale `P = exp L` one has `log N = 20*L`. -/
def reserve (L : ℝ) := exp (20*L / √(log (20*L)))

theorem reserve_pos (L : ℝ) : 0 < reserve L := exp_pos _

theorem sqrt_log_grows : Tendsto (fun L : ℝ => √(log (20*L))) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num)))

theorem reserve_subpower {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, reserve L ≤ mag L a := by
  filter_upwards [sqrt_log_grows.eventually (eventually_ge_atTop (20/a)),
    eventually_gt_atTop (0:ℝ)] with L hr hL
  have h := (div_le_iff₀ ha).mp hr
  have hp : 0 < √(log (20*L)) := lt_of_lt_of_le (by positivity : 0 < 20/a) hr
  exact exp_le_exp.mpr ((div_le_iff₀ hp).mpr (by linarith [mul_le_mul_of_nonneg_right h hL.le]))

private theorem reserve_aux :
    ∀ᶠ L : ℝ in atTop, ∃ R Z : ℝ, R = √(log (20*L)) ∧ 20 ≤ R ∧
      R^2 = log (20*L) ∧ Z^2 = 20*L ∧ 40*R^2 ≤ Z ∧ exp (10*R) ≤ Z := by
  filter_upwards [sqrt_log_grows.eventually (eventually_ge_atTop 20),
    (tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<20))).eventually
      (mag_absorb_linear 40 (show (0:ℝ)<1/2 by norm_num)),
    eventually_ge_atTop (1:ℝ)] with L hr hh hL
  let R := √(log (20*L))
  let Z := exp ((1/2)*log (20*L))
  have hpos : 0 < 20*L := by linarith
  have he : R^2 = log (20*L) := sq_sqrt (log_nonneg (by linarith))
  have hz : Z^2 = 20*L := by
    unfold Z
    rw [sq,← exp_add,show (1:ℝ)/2 * log (20*L) + 1/2 * log (20*L) =
      log (20*L) by ring,exp_log hpos]
  refine ⟨R,Z,rfl,hr,he,hz,?_,?_⟩
  · rw [he]
    simpa [Function.comp_def,mag,Z] using hh
  · have hR : 20 ≤ R := hr
    exact exp_le_exp.mpr (by nlinarith)

theorem reserve_large :
    ∀ᶠ L : ℝ in atTop, (20*L)^2 ≤ reserve L := by
  filter_upwards [reserve_aux, eventually_ge_atTop (1:ℝ)] with L h hL
  obtain ⟨R,Z,hR,hr,he,hz,h₁,_⟩ := h
  have hpos : 0 < 20*L := by linarith
  have hp : 0 < R := by linarith
  have h₃ : 2*R^3 ≤ 20*L := by
    have hc := pow_le_pow_left₀ (show 0 ≤ 40*R^2 by positivity) h₁ 2
    rw [hz] at hc
    linarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ R^3)]
  rw [reserve,← hR,← log_le_iff_le_exp (by positivity),log_pow,← he]
  push_cast
  exact (le_div_iff₀ hp).mpr (by linarith)

theorem reserve_grows : Tendsto reserve atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [reserve_large,eventually_ge_atTop c,eventually_ge_atTop (1:ℝ)]
    with L h h₁ h₂
  exact le_trans (by nlinarith : c ≤ (20*L)^2) h

theorem reserve_cost :
    ∀ᶠ L : ℝ in atTop, ∀ b : ℕ, (b:ℝ) ≤ mag L 60 → Cost b (reserve L) := by
  filter_upwards [reserve_aux,reserve_large,eventually_ge_atTop (1:ℝ)] with L h hL' hL
  obtain ⟨R,Z,hR,hr,he,hz,h₁,h₂⟩ := h
  have hp : 0 < R := by linarith
  have hZ : 0 < Z := (exp_pos _).trans_le h₂
  have hL₁ : 0 < L := by linarith
  intro b hb
  have hu (n : ℕ) (hn : n ≤ b) : log n ≤ 60*L := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [Nat.cast_zero,log_zero]; positivity
    exact (log_le_log (Nat.cast_pos.mpr hpos) ((Nat.cast_le.mpr hn).trans hb)).trans_eq
      (log_mag L 60)
  refine ⟨le_trans (by nlinarith : (1:ℝ) ≤ (20*L)^2) hL', ?_, ?_⟩
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Nat.divisors_zero,card_empty,Nat.cast_zero]; exact (reserve_pos _).le
    let δ := 1 / (10*R)
    have hd : 0 < δ := by unfold δ; positivity
    have hd' : δ ≤ 1 := (div_le_one (by positivity : 0 < 10*R)).mpr (by linarith)
    refine (Tail.pointwise hpos hd hd').trans ?_
    rw [Tail.cost,reserve,← hR,← exp_add,exp_le_exp,
      show 1/δ = 10*R by unfold δ; field_simp,show 2/δ = 20*R by unfold δ; field_simp; ring]
    have h₃ := (Nat.floor_le (exp_pos (10*R)).le).trans h₂
    have h₄ : log (20*R) ≤ 20*R := by
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 20*R)]
    have hx := mul_le_mul h₃ h₄ (log_nonneg (by linarith)) hZ.le
    have hy := mul_le_mul_of_nonneg_left (hu n hn) hd.le
    refine le_trans (add_le_add hx hy) ?_
    unfold δ
    field_simp
    linarith [mul_le_mul_of_nonneg_left h₁ hZ.le]
  · intro n hn
    have h₃ : 1 + (n:ℝ) ≤ 2*mag L 60 := by
      linarith [(Nat.cast_le.mpr hn : (n:ℝ) ≤ b),mag_one hL₁ (by norm_num : (0:ℝ)<60)]
    have h₄ := log_le_log (by positivity) h₃
    rw [log_mul (by norm_num) (mag_pos _ _).ne',log_mag] at h₄
    rw [Targets.height]
    refine le_trans ?_ hL'
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end BeyondBox.SparseSieve
