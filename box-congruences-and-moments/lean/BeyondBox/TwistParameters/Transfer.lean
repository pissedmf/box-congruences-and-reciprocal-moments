module

public import BeyondBox.TwistParameters.Primitive
public import BeyondBox.TwistParameters.Truncation
public import BeyondBox.TwistParameters.Local

/-!
# From ordinary tiles to primitive integral parameters
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Window

variable {V : Type*} {D : Strata} {accepted bad : Finset V} {height : V → ℝ}
  {part : V → ℕ} {X β L P A θ C κ δ : ℝ}

lemma compare (W : Window D height part accepted bad X β L P A θ C κ)
    {E M : ℝ} (h : ∀ b, |((selected W.box part (W.pass b)).card : ℝ) - M| ≤ E) :
    |(accepted.card : ℝ) - M| ≤ E + (bad.card : ℝ) +
      ((accepted.filter fun v => P < height v).card : ℝ) := by
  have hi : selected W.box part (W.pass false) ⊆ accepted ∪ bad := by
    intro v hv
    obtain ⟨hv, hv'⟩ := mem_filter.mp hv
    by_cases hb : v ∈ bad
    · exact mem_union_right _ hb
    · exact mem_union_left _ (W.inner v hv hb hv')
  have ho : accepted ⊆ (selected W.box part (W.pass true) ∪ bad) ∪
      (accepted.filter fun v => P < height v) := by
    intro v hv
    by_cases hp : P < height v
    · exact mem_union_right _ (mem_filter.mpr ⟨hv, hp⟩)
    apply mem_union_left
    by_cases hb : v ∈ bad
    · exact mem_union_right _ hb
    have hx := W.cover v hv (le_of_not_gt hp)
    exact mem_union_left _ (mem_filter.mpr ⟨hx, W.outer v hx hb hv⟩)
  have hl : ((selected W.box part (W.pass false)).card : ℝ) ≤
      accepted.card + (bad.card : ℝ) := by
    exact_mod_cast (card_le_card hi).trans (card_union_le _ _)
  have hu : (accepted.card : ℝ) ≤ (selected W.box part (W.pass true)).card + (bad.card : ℝ) +
      ((accepted.filter fun v => P < height v).card : ℝ) := by
    exact_mod_cast (card_le_card ho).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp (h false)).1,
    Nat.cast_nonneg (α := ℝ) (accepted.filter fun v => P < height v).card],
    by linarith [(abs_le.mp (h true)).2]⟩

lemma lattice (W : Window D height part accepted bad X β L P A θ C κ)
    (hL : 1 ≤ L) (hP : 1 ≤ P) (hC : 0 ≤ C) (b : Bool) :
    |sift L W.box part (W.pass b) -
      X ^ β * (∑ e ∈ cuts L, mob e.2 * weight (W.volume b) e)| ≤
      L^2 * (C * L ^ κ * (8 * C * P ^ (3/2 : ℝ))) := by
  have hp := zero_le_one.trans hP
  have hl := zero_le_one.trans hL
  rw [sift, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ (C * L ^ κ * (8 * C * P ^ (3/2 : ℝ)))
    fun e he => ?_).trans ?_
  · rw [mul_left_comm (X ^ β), ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mob_abs _)).trans
      ((W.regions b e he).power hP hC (by positivity))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cuts_card hl) (by positivity)

private lemma expense (hX : 1 ≤ X) (hδ : 0 < δ)
    (hθ : θ ≤ 1/16) (hκ : δ * (κ+3) ≤ β/4) :
    (X ^ δ)^2 * (C * (X ^ δ) ^ κ * (8 * C * (X ^ (β/2+δ/4)) ^ (3/2 : ℝ))) ≤
      8 * C^2 * X ^ (β - δ*θ) := by
  have hx : 0 < X := by linarith
  have hex : δ * (2 : ℕ) + δ * κ + (β/2 + δ/4) * (3/2) ≤ β - δ*θ := by
    push_cast
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX hex) (show 0 ≤ 8*C^2 by positivity))
  conv_rhs =>
    rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_mul_natCast hx.le,
      Real.rpow_mul hx.le, Real.rpow_mul hx.le]
  exact le_of_eq (by ring)

lemma discrepancy
    (W : Window D height part accepted bad X β (X ^ δ) (X ^ (β/2 + δ/4)) A θ C κ)
    (hX : 1 ≤ X) (hδ : 0 < δ) (hβ : δ ≤ β) (hC : 0 ≤ C)
    (hθ : 0 < θ ∧ θ ≤ 1/16) (hκ : δ * (κ+3) ≤ β/4) (b : Bool) :
    |sift (X ^ δ) W.box part (W.pass b) - D.constant * X ^ β| ≤
      (8 * C^2 + ∑' t, D.cost t) * X ^ (β - δ*θ) := by
  have hx : 0 < X := by linarith
  have hl := Real.one_le_rpow hX hδ.le
  have hp := Real.one_le_rpow hX (show 0 ≤ β/2+δ/4 by linarith)
  have hlat := (W.lattice hl hp hC b).trans (expense hX hδ hθ.2 hκ)
  rw [add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add hlat ?_)
  rw [mul_comm D.constant, ← mul_sub, abs_mul, abs_of_nonneg
    (show 0 ≤ X ^ β by positivity)]
  refine (mul_le_mul_of_nonneg_left ((W.approx b).error hl hθ)
    (show 0 ≤ X ^ β by positivity)).trans_eq ?_
  rw [← Real.rpow_mul hx.le, mul_neg, Real.rpow_neg hx.le, Real.rpow_sub hx]
  ring

end Window

end BeyondBox.TwistParameters
