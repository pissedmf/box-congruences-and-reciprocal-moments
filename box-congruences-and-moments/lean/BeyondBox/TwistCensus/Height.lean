module

public import BeyondBox.TwistCensus.Arithmetic
public import BeyondBox.TwistDirections.Exceptional

/-!
# Uniform height and square-part cutoffs for the full profile set
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open scoped Classical

namespace BeyondBox.TwistCensus

def hCost (A B : ℤ) := exp (2 * canonicalC A B)

def mCost (A B : ℤ) := sqrt (1 + |(A:ℝ)| + |(B:ℝ)|) * hCost A B ^ 2

lemma hc_pos (A B : ℤ) : 0 < hCost A B := exp_pos _

lemma mc_pos (A B : ℤ) : 0 < mCost A B := by unfold mCost hCost; positivity

/-- No positivity condition on the canonical height is included here.
The finitely many excluded directions are removed in the counting step. -/
structure Admits (A B : ℤ) (α X : ℝ) (v : Vec) : Prop extends Valid A B v where
  le : (D A B v : ℝ) ≤ X
  test : hh A B v ≤ (1/8+α) * log (D A B v)

variable {A B : ℤ} {α X η : ℝ} {v : Vec}

namespace Admits

lemma height (h : Admits A B α X v) (hd : 4*A^3+27*B^2 ≠ 0) :
    H v ≤ hCost A B * (D A B v : ℝ)^(1/4+2*α) := by
  have hp : 0 < (D A B v : ℝ) := by exact_mod_cast h.dpos
  rw [hCost, Real.rpow_def_of_pos hp, ← Real.exp_add, ← Real.log_le_iff_le_exp (H_pos h.reg)]
  linarith [h.lower hd, h.test]

lemma part (h : Admits A B α X v) (hd : 4*A^3+27*B^2 ≠ 0) :
    (sq A B v : ℝ) ≤ mCost A B * (D A B v : ℝ)^(4*α) := by
  have hp : 0 < (D A B v : ℝ) := by exact_mod_cast h.dpos
  have hr := h.height hd
  rw [H_eq h.reg] at hr
  have hq := rawQ_abs (A := A) (B := B) hr
  rw [raw_eq h.reg, h.factor, abs_of_nonneg (by positivity)] at hq
  exact multiplier_range hp (by positivity) hq

lemma cuts (h : Admits A B α X v) (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8) :
    H v ≤ hCost A B * sqrt X ∧ (sq A B v : ℝ) ≤ mCost A B * sqrt X := by
  have hp : 1 ≤ (D A B v : ℝ) := by exact_mod_cast (show 1 ≤ D A B v from h.dpos)
  have hb {r : ℝ} (hr : r ≤ 1/2) : (D A B v : ℝ)^r ≤ sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hp hr).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) h.le (by norm_num))
  exact ⟨(h.height hd).trans (mul_le_mul_of_nonneg_left (hb (by linarith)) (hc_pos _ _).le),
    (h.part hd).trans (mul_le_mul_of_nonneg_left (hb (by linarith)) (mc_pos _ _).le)⟩

end Admits

variable {n : ℕ} {P : Type} (T : Profiles n P)

lemma full_of_modulus (hx : 1 < X) (hη : η ≤ 1) (ha : α ≤ 1/8)
    (p : P) (hm : (T.m p : ℝ) ≤ X^(4*α+η)) : p ∈ T.full (4*α) η X := by
  have hp := zero_lt_one.trans hx
  have hlog := log_pos hx
  have hq : 0 < (T.m p : ℝ) := by exact_mod_cast T.mpos p
  have hb : 1 ≤ (T.bad p : ℝ) := by exact_mod_cast (show 1 ≤ T.bad p from T.badpos p)
  have he : ∀ i, 0 ≤ exponents T.good X p i := fun i =>
    div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ T.good p i from T.pos p i))) hlog.le
  have hl := Real.log_le_log hq hm
  rw [T.log_modulus hx, Real.log_rpow hp] at hl
  refine (T.mem _ _ _ _ X hx p).mpr ⟨⟨⟨he, ?_⟩, by simp⟩, ?_⟩
  · apply le_of_mul_le_mul_right _ hlog
    linarith [log_nonneg hb]
  · rw [← Real.log_le_log_iff (zero_lt_one.trans_le hb) (by positivity), Real.log_rpow hp]
    have ht : 0 ≤ total (exponents T.good X p) := sum_nonneg fun i _ => he i
    linarith [mul_nonneg ht hlog.le,
      mul_le_mul_of_nonneg_right (show 4*α+η ≤ 2 by linarith) hlog.le]

theorem captures (hd : 4*A^3+27*B^2 ≠ 0) (ha : 0 < α) (hb : α ≤ 1/8)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ v, Admits A B α X v →
      ∀ p : P, sq A B v = T.m p → p ∈ T.full (4*α) η X := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (mCost A B))] with X hx hX
  intro v hv p he
  apply full_of_modulus T hx hη' hb
  rw [← he, Real.rpow_add (zero_lt_one.trans hx), mul_comm (X ^ (4*α))]
  exact (hv.part hd).trans (mul_le_mul hX (Real.rpow_le_rpow
    (Nat.cast_nonneg _) hv.le (by positivity)) (by positivity) (by positivity))

end BeyondBox.TwistCensus
