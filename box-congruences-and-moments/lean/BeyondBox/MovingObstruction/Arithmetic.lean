module

public import BeyondBox.Limit.HeathBrown
public import Mathlib.Algebra.Order.Round

/-!
# Recurrence at the critical approximation scale
-/

@[expose] public section

noncomputable section

open Filter Real BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.MovingObstruction

variable {α t : ℝ}

/-- The rescaled error of the best integer approximation to `qα`.
The liminf takes values in the extended reals to distinguish divergence. -/
def criticalLiminf (α t : ℝ) : EReal :=
  liminf (fun q : ℕ =>
    (((q : ℝ) ^ (2 / t) * |(q : ℝ) * α - round ((q : ℝ) * α)| : ℝ) : EReal)) atTop

/-- Infinitely many approximants with one common bound. -/
def Recurrent (α t : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∃ᶠ q : ℕ in atTop, ∃ a : ℤ,
    (q : ℝ) ^ (2 / t) * |(q : ℝ) * α - a| ≤ L

theorem recurrent_iff_liminf : Recurrent α t ↔ criticalLiminf α t < ⊤ := by
  constructor
  · rintro ⟨L, _, h⟩
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_top L)
    refine liminf_le_of_frequently_le ?_
    refine h.mono ?_
    rintro q ⟨a, ha⟩
    apply EReal.coe_le_coe_iff.mpr
    exact (mul_le_mul_of_nonneg_left (round_le _ a) (by positivity)).trans ha
  intro h
  obtain ⟨L, hL, _⟩ := EReal.exists_between_coe_real h
  refine ⟨max L 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  unfold criticalLiminf at hL
  refine (frequently_lt_of_liminf_lt (h := hL)).mono fun q hq => ?_
  exact ⟨round ((q : ℝ) * α), (EReal.coe_lt_coe_iff.mp hq).le.trans (le_max_left _ _)⟩

theorem scaled_error {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (q : ℝ) ^ (2 / t) * |(q : ℝ) * α - a| =
    |α - (a : ℝ) / q| * (q : ℝ) ^ (1 + 2 / t) := by
  have hp : (0 : ℝ) < q := by positivity
  rw [rpow_add hp, rpow_one, show (q : ℝ) * α - a = q * (α - a / (q : ℝ)) by
    rw [mul_sub, mul_div_cancel₀ _ hp.ne'], abs_mul, abs_of_pos hp]
  ring

theorem recurrent_of_liouvilleWith (h : LiouvilleWith (1 + 2 / t) α) : Recurrent α t := by
  obtain ⟨L, hL, hf⟩ := h.exists_pos
  refine ⟨L, hL, hf.mono ?_⟩
  rintro q ⟨hq, a, _, ha⟩
  have hp : 0 < q := hq
  refine ⟨a, ?_⟩
  rw [scaled_error hp]
  exact ((lt_div_iff₀ (by positivity)).mp ha).le

theorem recurrent_iff_liouvilleWith (hα : Irrational α) :
    Recurrent α t ↔ LiouvilleWith (1 + 2 / t) α := by
  refine ⟨?_, recurrent_of_liouvilleWith⟩
  rintro ⟨L, _, hf⟩
  refine ⟨L + 1, (hf.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro q ⟨⟨a, ha⟩, hq⟩
  refine ⟨a, ?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      hα.ne_rat ((a : ℚ) / q)
  rw [lt_div_iff₀ (by positivity), ← scaled_error hq]
  exact ha.trans_lt (lt_add_one L)

/-- Strictly above the threshold, including infinite irrationality exponent. -/
theorem recurrent_of_exponent (h : ((1 + 2 / t : ℝ) : EReal) < Limit.exponent α) :
    Recurrent α t := by
  obtain ⟨_, ⟨p, rfl, hf⟩, hp⟩ := lt_sSup_iff.mp h
  have hli : LiouvilleWith p α := by
    refine ⟨1, hf.mono ?_⟩
    rintro q ⟨a, ha, hq⟩
    exact ⟨a, ha, by rwa [one_div, ← rpow_neg (by positivity)]⟩
  exact recurrent_of_liouvilleWith (hli.mono (EReal.coe_lt_coe_iff.mp hp).le)

end BeyondBox.MovingObstruction
