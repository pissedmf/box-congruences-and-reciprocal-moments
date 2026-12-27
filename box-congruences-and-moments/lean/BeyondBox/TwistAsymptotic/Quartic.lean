module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Binary twist quartics and the affine stabilizer
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The homogeneous quartic attached to the depressed cubic. -/
def quartic (A B x y : ℚ) : ℚ := y * (x ^ 3 + A * x * y ^ 2 + B * y ^ 3)

def cubic (A B r : ℚ) : ℚ := r ^ 3 + A * r + B

/-- Separability at rational roots suffices in the rational line argument. -/
def SimpleRoots (A B : ℚ) : Prop :=
  ∀ r : ℚ, cubic A B r = 0 → 3 * r ^ 2 + A ≠ 0

theorem simpleRoots_of_disc {A B : ℚ} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    SimpleRoots A B := by
  intro r hr hd
  apply h
  unfold cubic at hr
  have ha : A = -(3 * r ^ 2) := by linarith
  subst A
  have hb : B = 2 * r ^ 3 := by linarith
  rw [hb]
  ring

theorem quartic_scale (A B x y t : ℚ) :
    quartic A B (t * x) (t * y) = t ^ 4 * quartic A B x y := by
  unfold quartic
  ring

theorem quartic_root {A B a c : ℚ} (hc : c ≠ 0) (h : quartic A B a c = 0) :
    cubic A B (a / c) = 0 := by
  unfold quartic at h
  unfold cubic
  field_simp
  linear_combination (mul_eq_zero.mp h).resolve_left hc

theorem root_involution {A B r : ℚ} (hr : cubic A B r = 0) (x y : ℚ) :
    quartic A B (r * x + (2 * r ^ 2 + A) * y) (x - r * y) =
      (3 * r ^ 2 + A) ^ 2 * quartic A B x y := by
  unfold cubic at hr
  have hb : B = -(r ^ 3 + A * r) := by linarith
  rw [hb]
  unfold quartic
  ring

private theorem scale_rigid {A B p d u : ℚ} (hs : SimpleRoots A B) (hu : u ≠ 0)
    (h3 : d * p ^ 3 = u ^ 2) (h1 : A * (p * d ^ 3 - u ^ 2) = 0)
    (h0 : B * (d ^ 4 - u ^ 2) = 0) : p = d := by
  have hd : d ≠ 0 := by
    intro h
    rw [h, zero_mul] at h3
    exact (pow_ne_zero 2 hu) h3.symm
  have hp : p ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0), mul_zero] at h3
    exact (pow_ne_zero 2 hu) h3.symm
  by_cases hb : B = 0
  · have ha : A ≠ 0 := by simpa using hs 0 (by simp [cubic, hb])
    have h2 := (mul_eq_zero.mp h1).resolve_left ha
    have he : (p * d) * ((p - d) * (p + d)) = 0 := by linear_combination h3 - h2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hp hd)) with he | he
    · exact sub_eq_zero.mp he
    · have hp' : p = -d := by linarith
      rw [hp'] at h3
      nlinarith [sq_pos_of_ne_zero hu, sq_nonneg (d ^ 2)]
  · have h4 := (mul_eq_zero.mp h0).resolve_left hb
    have he : d * ((p - d) * (p ^ 2 + p * d + d ^ 2)) = 0 := by
      linear_combination h3 - h4
    have hpos : 0 < p ^ 2 + p * d + d ^ 2 := by
      nlinarith [sq_nonneg (2 * p + d), sq_pos_of_ne_zero hd]
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)).resolve_right
      hpos.ne')

/-- An affine rational change preserving the quartic up to a nonzero square
acts trivially on the projective line. Finite differences extract the coefficients. -/
theorem affine_rigid {A B p q d u : ℚ} (hs : SimpleRoots A B) (hu : u ≠ 0)
    (h : ∀ x : ℚ, quartic A B (p * x + q) d = u ^ 2 * quartic A B x 1) :
    p = d ∧ q = 0 := by
  unfold quartic at h
  have h3 : d * p ^ 3 = u ^ 2 := by
    linear_combination (h 2 - 3 * h 1 + 3 * h 0 - h (-1)) / 6
  have hq : d * p ^ 2 * q = 0 := by
    linear_combination (h 1 + h (-1) - 2 * h 0) / 6
  have hq' : q = 0 := by
    apply (mul_eq_zero.mp hq).resolve_left
    intro he
    apply pow_ne_zero 2 hu
    linear_combination p * he - h3
  subst q
  refine ⟨scale_rigid hs hu h3 ?_ ?_, rfl⟩
  · linear_combination h 1 - h 0 - h3
  · linear_combination h 0

end BeyondBox.TwistAsymptotic
