module

public import BeyondBox.TwistDirections.ExtensionLoss
public import BeyondBox.TwistDirections.Budget

/-!
# Summed lattice discrepancies in the two ranges
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

variable {n : ℕ} {P V W : Type*} {T : Profiles n P} {J : Finset (Fin n)}
  {α η X C E z v M : ℝ} {K : ℕ} {G : Census T V J α η X C E}
  {long : Bool}

namespace Rows

def ordinary (D : Rows G W v z K) (lam : Entry P W → ℝ) :=
  D.retained.filter fun y => ¬ T.Exceptional J y.1 (lam y)

/-- The pointwise planar discrepancy and the lift bound in the retained range. -/
structure Bounds (D : Rows G W v z K) (lam : Entry P W → ℝ) (M : ℝ) : Prop where
  roots : ∀ p ∈ T.core J (4*α) η X, ∀ k ∈ Icc 1 K,
    (((D.table p).roots k).card:ℝ) ≤ M^2 * T.b p * T.m p
  minimum : ∀ y ∈ D.retained, 1 ≤ lam y
  point : ∀ y ∈ D.retained, D.err y ≤ M * (1 + T.dilation X y.1 / lam y)

variable {D : Rows G W v z ⌊X^(truncExp long η)⌋₊} {lam : Entry P W → ℝ}

theorem Bounds.number (H : D.Bounds lam M) (h : Margins long α η X M)
    (hη : 0 < η) :
    (D.retained.card:ℝ) ≤ M^2 * X^(truncExp long η) * X^(cutoffExp α η) *
      majorMass T J α η X := by
  have hx : 0 < X := zero_lt_one.trans h.xpos
  have hm := h.mpos
  have hb : 0 ≤ majorMass T J α η X := majorMass_nonneg
  have he := D.weighted_le (M := M^2) (fun _ => 1) (by simp)
    (r := X^(cutoffExp α η)) (by positivity)
    (fun _ hp => by simpa using T.modulus_le h.xpos hη hp) H.roots
  rw [sum_const,nsmul_eq_mul,mul_one] at he
  refine he.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.index (sq_nonneg _)) (by positivity)) hb

theorem Bounds.weighted (H : D.Bounds lam M) (h : Margins long α η X M) :
    (∑ e ∈ D.retained, (T.m e.1:ℝ)⁻¹) ≤
      M^2 * X^(truncExp long η) * majorMass T J α η X := by
  have he := D.weighted_le (M := M^2) (fun p => (T.m p:ℝ)⁻¹) (by intro; positivity)
    (r := 1) (sq_nonneg _) (fun p _ => by
      have hp : (T.m p:ℝ) ≠ 0 := by exact_mod_cast (T.mpos p).ne'
      exact (mul_inv_cancel₀ hp).le) H.roots
  rw [mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.index (sq_nonneg _)) majorMass_nonneg)

theorem Bounds.count_error (H : D.Bounds lam M) (h : Margins long α η X M)
    (hη : 0 < η) :
    M * (D.retained.card:ℝ) ≤ (Real.sqrt X / M) * majorMass T J α η X := by
  have hx : 0 < X := zero_lt_one.trans h.xpos
  have hb : 0 ≤ majorMass T J α η X := majorMass_nonneg
  have hs := save_power (X := Real.sqrt X) h.budget (by positivity : 0 ≤ X^(truncExp long η) *
    X^(cutoffExp α η)) (by rw [← mul_assoc]; exact h.moduli) (by decide : 3 < 20)
  exact (mul_le_mul_of_nonneg_left (H.number h hη) h.mpos.le).trans
    (by linarith [mul_le_mul_of_nonneg_right hs hb])

theorem Bounds.short (H : D.Bounds lam M) (h : Margins long α η X M) (hl : long = false)
    (hη : 0 < η) :
    (∑ e ∈ D.retained, D.err e) ≤ (Real.sqrt X / M) * (2 * majorMass T J α η X) := by
  have hx : 0 < X := zero_lt_one.trans h.xpos
  have hm := h.mpos
  have hb : 0 ≤ majorMass T J α η X := majorMass_nonneg
  have ht (y) (hy : y ∈ D.retained) :
      D.err y ≤ M * (1 + X^(windowExp α η)) := by
    refine (H.point y hy).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hm.le)
    exact (div_le_self (T.dilation_pos hx _).le (H.minimum y hy)).trans
      (T.U_le h.xpos hη (D.mem_retained.mp hy).1)
  refine (sum_le_sum ht).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hs := save_power (X := Real.sqrt X) h.budget (by positivity : 0 ≤
    X^(truncExp long η)*X^(cutoffExp α η)*X^(windowExp α η))
    (by rw [← mul_assoc, ← mul_assoc]; exact h.regular hl) (by decide : 3 < 20)
  have hu := mul_le_mul_of_nonneg_left (H.number h hη)
    (by positivity : 0 ≤ M * X^(windowExp α η))
  linarith [H.count_error h hη, mul_le_mul_of_nonneg_right hs hb]

theorem Bounds.long_range (H : D.Bounds lam M) (h : Margins long α η X M) (hl : long = true)
    (hη : 0 < η) (hi : (∑ e ∈ D.ordinary lam, (lam e)⁻¹) ≤ 5*M^5) :
    (∑ e ∈ D.retained, D.err e) ≤
      (Real.sqrt X / M) * (2 * majorMass T J α η X + 5) := by
  have hx : 0 < X := zero_lt_one.trans h.xpos
  have hm := h.mpos
  have hb : 0 ≤ majorMass T J α η X := majorMass_nonneg
  let g := fun y : Entry P W => if ¬T.Exceptional J y.1 (lam y) then (lam y)⁻¹ else 0
  have ht (y) (hy : y ∈ D.retained) : D.err y ≤ M *
      (1 + X^(faceExp η)*Real.sqrt X*(T.m y.1:ℝ)⁻¹ + X^(windowExp α η)*g y) := by
    have hp := (D.mem_retained.mp hy).1
    have hu : 0 < lam y := zero_lt_one.trans_le (H.minimum y hy)
    refine (H.point y hy).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
    by_cases hs : T.Exceptional J y.1 (lam y)
    · simp only [g,hs,not_true_eq_false,ite_false,mul_zero,add_zero]
      rw [← div_eq_mul_inv]
      exact add_le_add le_rfl (T.exceptional_le h.xpos hp hu hs)
    · simp only [g,ite_eq_left hs]
      rw [div_eq_mul_inv]
      exact add_le_add (le_add_of_nonneg_right (by positivity))
        (mul_le_mul_of_nonneg_right (T.U_le h.xpos hη hp) (by positivity))
  have h1 := H.count_error h hη
  have h2 : M * (X^(faceExp η)*Real.sqrt X*
      (∑ e ∈ D.retained, (T.m e.1:ℝ)⁻¹)) ≤ Real.sqrt X/M * majorMass T J α η X := by
    have hs := save_power (X := 1) h.budget
      (by positivity : 0 ≤ X^(truncExp long η)*X^(faceExp η))
      (by rw [← mul_assoc]; exact h.singular hl) (by decide : 3 < 20)
    have hu := mul_le_mul_of_nonneg_left (H.weighted h)
      (by positivity : 0 ≤ M * X^(faceExp η)*Real.sqrt X)
    have hw := mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ Real.sqrt X * majorMass T J α η X)
    simp only [div_eq_mul_inv] at hw ⊢
    linarith
  have h3 : M * (X^(windowExp α η) * (∑ e ∈ D.retained, g e)) ≤
      Real.sqrt X / M * 5 := by
    have hs := save_power (X := Real.sqrt X) h.budget (by positivity : 0 ≤ X^(windowExp α η))
      h.windows (by decide : 6 < 20)
    have hq : ∑ e ∈ D.retained, g e ≤ 5*M^5 := by rw [ordinary,sum_filter] at hi; exact hi
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ M * X^(windowExp α η))]
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    ← mul_sum,← mul_sum]
  linarith

end Rows

end BeyondBox.TwistDirections
