module

public import BeyondBox.SphereCaps.Irrational
public import BeyondBox.SphereCaps.Scale

/-!
# The cap estimate including real centres
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.SphereCaps

theorem of_rational {Q : Form} (h : RationalEstimate Q) : CubeBound Q := by
  intro ε hε
  obtain ⟨A,hA,h⟩ := h ε hε
  refine ⟨2*A,by positivity,?_⟩
  intro c R z r S hR hr hs
  have hp := estimate_one hε hr (Nat.cast_nonneg (den c)) hR
  by_cases hc : ∃ b, Den c b
  · obtain ⟨b,hb,w,hw⟩ := hc
    let d : Vec ℚ := fun i => (w i : ℚ) / b
    have hd : c = embed d := by
      funext i
      change c i = ((w i : ℚ) / b : ℚ)
      push_cast
      apply (eq_div_iff (by positivity)).mpr
      rw [mul_comm,hw]
    rw [hd] at hs ⊢
    refine (h d R z r S hR hr hs).trans ?_
    rw [← hd]
    exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hp)
  rcases S.eq_empty_or_nonempty with h₀ | h₀
  · rw [h₀,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (zero_le_one.trans hp)
  obtain ⟨d,T,ht,he⟩ := Q.large_rational hc hs h₀
  have ht' := (sq_nonneg r).trans_lt ht
  have hb : 1 ≤ (den (embed d) : ℝ) := Nat.one_le_cast.mpr (den_spec (den_rat d)).1
  have h₁ : r^2 / (den (embed d) * T) ≤ (1 : ℝ) :=
    (div_le_one (by positivity)).mpr (ht.le.trans (le_mul_of_one_le_left ht'.le hb))
  refine (h d T z r S ht' hr he).trans ?_
  rw [show den c = 0 by rw [den,dite_eq_right hc],Nat.cast_zero]
  simp only [estimate,zero_mul,div_zero,add_zero,mul_one]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ A * (1+r)^ε by positivity)
  linarith only [h₂]

end BeyondBox.SphereCaps
