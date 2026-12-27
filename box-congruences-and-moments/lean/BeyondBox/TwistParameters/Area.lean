module

public import BeyondBox.TwistParameters.Local
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Uniform control of polar area in the binding case
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Polar

/-- The upper or lower margin about a radius sampled in a cell. -/
def edge (b : Bool) (u a : ℝ) : ℝ := if b then a + u else max 0 (a-u)

lemma edge_order {a r u : ℝ} (hr : 0 ≤ r) (he : |r-a| ≤ u) :
    edge false u a ≤ r ∧ r ≤ edge true u a := by
  obtain ⟨hl, hu⟩ := abs_le.mp he
  simp only [edge, Bool.false_eq_true, ↓reduceIte, max_le_iff]
  exact ⟨⟨hr, by linarith⟩, by linarith⟩

lemma edge_dist {a r u : ℝ} (hr : 0 ≤ r) (he : |r-a| ≤ u) (b : Bool) :
    |edge b u a - r| ≤ 2*u := by
  have hp := (abs_nonneg _).trans he
  obtain ⟨hl, hu⟩ := abs_le.mp he
  rw [abs_le, edge]
  split
  · constructor <;> linarith
  · constructor <;> linarith [le_max_right 0 (a-u),
      max_le hr (show a-u ≤ r by linarith)]

/-- The cutoff is zero on forbidden signs, and may be any sufficiently large
constant when the form imposes no radial constraint. -/
def slice (a z : ℝ) : ℝ := min a z ^ 2 / 2

lemma slice_bound {a z B : ℝ} (ha : 0 ≤ a) (hb : a ≤ B) (hz : 0 ≤ z) :
    |slice a z| ≤ B^2 / 2 := by
  rw [slice, abs_of_nonneg (by positivity : 0 ≤ min a z ^ 2 / 2)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_min ha hz)
    ((min_le_left a z).trans hb) 2) (by norm_num)

lemma slice_change {a r z B u : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hb : a ≤ B) (hc : r ≤ B) (he : |a-r| ≤ u) :
    |slice a z - slice r z| ≤ u * B := by
  have h0 : 0 ≤ u := (abs_nonneg _).trans he
  have h : |min a z - min r z| ≤ u := by
    rw [abs_le] at he ⊢
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  have hp : 0 ≤ (min a z + min r z) / 2 := by
    have hx := le_min ha hz
    have hy := le_min hr hz
    positivity
  rw [show slice a z - slice r z =
    (min a z - min r z) * ((min a z + min r z)/2) by unfold slice; ring,
    abs_mul, abs_of_nonneg hp]
  exact mul_le_mul h (by linarith [min_le_left a z, min_le_left r z]) hp h0

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A common real sector supplies a lower bound with the same Haar mass on
every nonempty stratum. -/
lemma sector {μ : Measure Ω} [IsFiniteMeasure μ] {R Z : Ω → ℝ}
    {S : Set Ω} (hs : MeasurableSet S) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ S, a ≤ R x ∧ a ≤ Z x) (hi : Integrable (fun x => slice (R x) (Z x)) μ) :
    μ.real S * (a^2 / 2) ≤ ∫ x, slice (R x) (Z x) ∂μ := by
  have hb : Integrable (S.indicator fun _ => a^2 / 2) μ :=
    (integrable_const _).indicator hs
  have he := integral_mono hb hi (by
    intro x
    change S.indicator (fun _ => a^2 / 2) x ≤ slice (R x) (Z x)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, slice]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha
        (le_min (h x hx).1 (h x hx).2) 2) (by norm_num)
    · rw [Set.indicator_of_notMem hx, slice]
      positivity)
  rwa [integral_indicator_const _ hs, smul_eq_mul] at he

private lemma absorb (D : Strata) {A : ℝ} (h : A ≤ D.cap) (t : ℕ) :
    A * D.mass t ≤ D.envelope t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Strata.envelope, D.zero]
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
  exact (mul_le_mul_of_nonneg_right h (D.nonneg _)).trans
    (le_mul_of_one_le_right (mul_nonneg D.cap_pos.le (D.nonneg _))
      (one_le_rpow ht' (by norm_num)))

/-- Integrate in angle and in the finite-place variables on each stratum.
Only pointwise radial control is needed. The area error does not increase
with the number of angular cells. -/
theorem approx {D : Strata} {μ : ℕ → Measure Ω} {R S : Ω → ℝ}
    {Z : ℕ → Ω → ℝ} {A B E L θ : ℝ}
    (hf : ∀ t, IsFiniteMeasure (μ t))
    (hm : ∀ t, (μ t).real Set.univ = A * D.mass t)
    (hcap : B^2/2 * A ≤ D.cap) (he : E * B * A ≤ D.cap)
    (hr : ∀ x, 0 ≤ R x ∧ R x ≤ B) (hs : ∀ x, 0 ≤ S x ∧ S x ≤ B)
    (hz : ∀ t x, 0 ≤ Z t x) (hL : 1 ≤ L)
    (hd : ∀ x, |S x - R x| ≤ E * L ^ (-θ))
    (hi : ∀ t, Integrable (fun x => slice (R x) (Z t x)) (μ t))
    (hj : ∀ t, Integrable (fun x => slice (S x) (Z t x)) (μ t))
    (hD : ∀ t, D.integral t = ∫ x, slice (R x) (Z t x) ∂μ t) :
    Approx D (fun s t => ∫ x, slice (S x) (Z s x) ∂μ t) L θ := by
  constructor
  · intro s t _
    have := hf t
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B^2/2)
      (Eventually.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact slice_bound (hs x).1 (hs x).2 (hz s x)
    · rw [hm, ← mul_assoc]
      exact absorb D hcap _
  · intro t _
    have := hf t
    rw [hD, ← integral_sub (hj _) (hi _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := E * L ^ (-θ) * B)
      (Eventually.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact slice_change (hs x).1 (hr x).1 (hz t x) (hs x).2 (hr x).2 (hd x)
    · have hl := zero_le_one.trans hL
      rw [hm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (absorb D he t)
        (show 0 ≤ L ^ (-θ) by positivity))
      exact le_of_eq (by ring)

end Polar

end BeyondBox.TwistParameters
