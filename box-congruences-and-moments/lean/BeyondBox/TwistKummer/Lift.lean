module

public import BeyondBox.TwistKummer.View
public import BeyondBox.TwistKummer.Jacobian

/-!
# A fixed binary cover attached to a rational component
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistKummer

variable {I : Type*} [Nonempty I] {A B : ℤ}

namespace Parametrization

private theorem chart_value (R : Parametrization (cubic A B) I)
    {g : ℕ} (F : BinaryForm g) (s : RationalMap) (t : ℚ)
    (p : View (cubic A B) I) (hx : ∀ i, (R.x i).At t (p.x i))
    (hz : ∀ i, (R.z i).At t (p.z i))
    (w : ℚ) (hs : s.At t w)
    (he : cubic A B (p.x none) = (F.poly.map (Int.castRingHom ℚ)).eval t * w ^ 2) :
    ∃ v : ChartValue (cubic A B) I,
      (Presentation.mk F R.x R.z s R.coprime R.degrees).At t v ∧
      p.x = v.x ∧ p.z = v.z := by
  let b := (t.den : ℚ) ^ (g + 1)
  have hb : b ≠ 0 := pow_ne_zero _ (by exact_mod_cast t.den_ne_zero)
  have hpow : (t.den:ℚ)^(2*g+2) = b^2 := by
    unfold b
    rw [← pow_mul, show 2*g+2 = (g+1)*2 by omega]
  have hc : cubic A B (p.x none) = (F.value t.num t.den : ℚ) * (w/b)^2 := by
    rw [he, F.evaluate, hpow, div_pow]
    field_simp
  have hF : F.value t.num t.den ≠ 0 := by
    intro h
    apply p.first_ne
    simpa [h] using hc
  have hw : w/b ≠ 0 := by
    intro h
    apply p.first_ne
    simpa [h] using hc
  refine ⟨⟨p.x, p.z, _, _, hF, hw, hc, p.equation⟩, ?_, rfl, rfl⟩
  refine ⟨rfl, ?_, hx, hz⟩
  change s.At t (w/b * b)
  rwa [div_mul_cancel₀ _ hb]

/-- The binary cover is constructed from the first coordinate only.
The remaining faces determine the other odd ordinates. -/
theorem presentation (R : Parametrization (cubic A B) I) (h : NoLine A B) :
    ∃ g : ℕ, ∃ Q : Presentation g I, ∃ U : Set (ChartValue (cubic A B) I),
      Q.Regular U ∧ ∀ p, R.Hits p → ∃ v ∈ U, p.x = v.x ∧ p.z = v.z := by
  obtain ⟨g, F, s, hs⟩ := clear_cubic h (R.x none) (R.coprime none) (R.degrees none)
  let Q : Presentation g I := ⟨F, R.x, R.z, s, R.coprime, R.degrees⟩
  let U : Set (ChartValue (cubic A B) I) := {v | ∃ t : ℚ, Q.At t v}
  have aux (t : ℚ) (p : View (cubic A B) I) (hx : ∀ i, (R.x i).At t (p.x i))
      (hz : ∀ i, (R.z i).At t (p.z i)) :
      ∃ v ∈ U, Q.At t v ∧ p.x = v.x ∧ p.z = v.z := by
    obtain ⟨w, hw, he⟩ := hs t _ (hx none)
    obtain ⟨v, hv, ha⟩ := R.chart_value F s t p hx hz w hw he
    exact ⟨v, ⟨t, hv⟩, hv, ha⟩
  refine ⟨g, Q, U, ⟨fun _ hv ↦ hv, ?_⟩, ?_⟩
  · filter_upwards [R.generic] with t ht
    obtain ⟨p, hx, hz⟩ := ht
    obtain ⟨v, hv, he, _⟩ := aux t p hx hz
    exact ⟨v, hv, he⟩
  · rintro p ⟨t, hx, hz⟩
    obtain ⟨v, hv, _, he⟩ := aux t p hx hz
    exact ⟨v, hv, he⟩

theorem lift [Fintype I] {E : Type*} [AddCommGroup E] {e : Evaluation E}
    (R : Parametrization (cubic A B) I) (h : NoLine A B) (hj : JacobianInput e (cubic A B) I) :
    ∃ C : Cover e (cubic A B) I, ∀ P : Points (cubic A B) I,
      R.Hits P.view → C.Specializes P := by
  obtain ⟨g, Q, U, hu, hpres⟩ := R.presentation h
  obtain ⟨J⟩ := hj g Q U hu
  refine ⟨⟨g, U, Q, hu, J⟩, ?_⟩
  intro P hp
  obtain ⟨v, hv, hx, hz⟩ := hpres P.view hp
  exact ⟨v, hv, v.recovery ⟨P.view_x.symm.trans hx, fun i ↦ congrFun hz i⟩⟩

end Parametrization

end BeyondBox.TwistKummer
