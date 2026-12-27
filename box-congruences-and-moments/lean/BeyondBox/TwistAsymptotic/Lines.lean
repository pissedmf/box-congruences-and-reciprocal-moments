module

public import BeyondBox.TwistAsymptotic.Quartic

/-!
# Rational lines on a quartic collision surface
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The projective action of translation by the point over a finite root. -/
def translateX (A r x : ℚ) : ℚ := (r * x + (2 * r ^ 2 + A)) / (x - r)

/-- A second vector on a rational line can be chosen with second coordinate
zero, by subtracting a multiple of the point `[x : 1 : z*y : z]`. -/
def OnLine (A B u x y : ℚ) : Prop :=
  ∃ z p q r : ℚ, z ≠ 0 ∧ (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) ∧
    ∀ s t : ℚ, quartic A B (s * (z * y) + t * q) (s * z + t * r) =
      u ^ 2 * quartic A B (s * x + t * p) s

private theorem no_constant {A B X Y q r : ℚ} (hne : quartic A B X Y ≠ 0)
    (h : ∀ t : ℚ, quartic A B (X + t * q) (Y + t * r) = quartic A B X Y) :
    q = 0 ∧ r = 0 := by
  have hr : r = 0 := by
    by_contra hr
    have he := h (-Y / r)
    rw [div_mul_cancel₀ _ hr, add_neg_cancel] at he
    exact hne (by simpa [quartic] using he.symm)
  refine ⟨?_, hr⟩
  by_contra hq
  have hall (a : ℚ) : quartic A B a Y = quartic A B X Y := by
    have he := h ((a - X) / q)
    rw [div_mul_cancel₀ _ hq, show X + (a - X) = a by ring, hr, mul_zero, add_zero] at he
    exact he
  have hy : Y = 0 := by
    unfold quartic at hall
    linear_combination (hall 2 - 3 * hall 1 + 3 * hall 0 - hall (-1)) / 6
  exact hne (by simp [quartic, hy])

private theorem graph_rigid {A B a b c d u x y z : ℚ} (hs : SimpleRoots A B)
    (hu : u ≠ 0) (hx : cubic A B x ≠ 0) (hz : z ≠ 0)
    (hinf : quartic A B a c = 0)
    (h : ∀ t : ℚ, quartic A B (a * t + b) (c * t + d) = u ^ 2 * quartic A B t 1)
    (hy : a * x + b = z * y) (hz' : c * x + d = z) :
    y = x ∨ ∃ r, cubic A B r = 0 ∧ y = translateX A r x := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul, zero_add] at h hz'
    obtain ⟨ha, hb⟩ := affine_rigid hs hu h
    left
    apply mul_left_cancel₀ hz
    rw [← hy, ha, hb, add_zero, hz']
  · let r := a / c
    have hr : cubic A B r = 0 := quartic_root hc hinf
    have har : a = r * c := (div_mul_cancel₀ _ hc).symm
    have he (t : ℚ) :
        quartic A B ((r * a + (2 * r ^ 2 + A) * c) * t + (r * b + (2 * r ^ 2 + A) * d))
          (b - r * d) = ((3 * r ^ 2 + A) * u) ^ 2 * quartic A B t 1 := by
      have h₁ := root_involution hr (a * t + b) (c * t + d)
      rw [h t, show a * t + b - r * (c * t + d) = b - r * d by rw [har]; ring] at h₁
      rw [show (r * a + (2 * r ^ 2 + A) * c) * t + (r * b + (2 * r ^ 2 + A) * d) =
        r * (a * t + b) + (2 * r ^ 2 + A) * (c * t + d) by ring, h₁]
      ring
    obtain ⟨h₁, h₂⟩ := affine_rigid hs (mul_ne_zero (hs r hr) hu) he
    refine Or.inr ⟨r, hr, ?_⟩
    have hxr : x - r ≠ 0 := sub_ne_zero.mpr (fun hxr => hx (by rw [hxr]; exact hr))
    apply (eq_div_iff hxr).2
    apply mul_left_cancel₀ hz
    have ha' : a - r * c = 0 := sub_eq_zero.mpr har
    linear_combination (r - x) * hy + (r * x + (2 * r ^ 2 + A)) * hz' -
      x * h₁ - h₂ + x ^ 2 * ha'

/-- Every rational line through a pair of nonbranch directions gives only
the original direction or one of its finite-root translates. -/
theorem line_rigid {A B u x y : ℚ} (hs : SimpleRoots A B) (hu : u ≠ 0)
    (hx : cubic A B x ≠ 0) (h : OnLine A B u x y) :
    y = x ∨ ∃ r, cubic A B r = 0 ∧ y = translateX A r x := by
  obtain ⟨z, p, q, r, hz, hv, he⟩ := h
  have hp : p ≠ 0 := by
    intro hp
    have h0 : quartic A B (z * y) z = u ^ 2 * cubic A B x := by
      simpa [quartic, cubic] using he 1 0
    have hne : quartic A B (z * y) z ≠ 0 := by rw [h0]; exact mul_ne_zero (pow_ne_zero _ hu) hx
    have hc (t : ℚ) : quartic A B (z * y + t * q) (z + t * r) = quartic A B (z * y) z := by
      rw [h0]
      simpa [quartic, cubic, hp] using he 1 t
    obtain ⟨hq, hr⟩ := no_constant hne hc
    exact hv.elim (· hp) (fun hqr => hqr.elim (· hq) (· hr))
  apply graph_rigid (a := q / p) (b := z * y - q / p * x) (c := r / p)
    (d := z - r / p * x) hs hu hx hz
  · have hinf := he 0 (1 / p)
    rw [zero_mul, zero_add, zero_mul, zero_add, zero_mul, zero_add,
      show 1 / p * q = q / p by ring, show 1 / p * r = r / p by ring] at hinf
    simpa [quartic] using hinf
  · intro t
    have ht := he 1 ((t - x) / p)
    rw [one_mul, one_mul, one_mul, div_mul_cancel₀ _ hp, show x + (t - x) = t by ring] at ht
    rw [show q / p * t + (z * y - q / p * x) = z * y + (t - x) / p * q by ring,
        show r / p * t + (z - r / p * x) = z + (t - x) / p * r by ring, ht]
  · ring
  · ring

end BeyondBox.TwistAsymptotic
