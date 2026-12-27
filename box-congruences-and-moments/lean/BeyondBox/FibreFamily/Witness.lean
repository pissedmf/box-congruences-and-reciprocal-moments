module

public import BeyondBox.FibreFamily.Jets

/-!
# Leading terms of fixed witnesses and of frozen displacements
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D W : Scale K} {A : Subfield K}
  {z r : K} {m b a : ℕ} {γ t : ℝ} {R : Root D A r m} {p : K[X]}

/-- These are the properties used of a depth valuation on a fixed
Laurent witness. -/
structure Depth (D W : Scale K) (A : Subfield K) (z : K) (t : ℝ) : Prop where
  extension : ∀ x ∈ A, ∀ u, D.high x u → W.high x u
  parameter : W.Exact z t
  nonneg : 0 ≤ t

theorem Depth.exact {x : K} (H : Depth D W A z t) (hx : x ∈ A)
    {u : ℝ} (h : D.Exact x u) : W.Exact x u :=
  ⟨h.nz,H.extension x hx _ h.high,H.extension _ (A.inv_mem hx) _ h.reciprocal⟩

/-- A scalar witness after clearing a pole of order at most $b$.
At the nonzero leading term the inclined bound is attained. -/
structure Witness (D : Scale K) (A : Subfield K) (p : K[X]) (m b a : ℕ) : Prop where
  positive : 0 < m
  ground : ∀ i, p.coeff i ∈ A
  order : X^a ∣ p
  slope : ∀ i, D.high (p.coeff i) (((i:ℝ)-b)/m)
  leading : D.Exact (p.coeff a) (((a:ℝ)-b)/m)

theorem Witness.evaluate (h : Witness D A p m b a) (H : Depth D W A z t) :
    W.Exact (p.eval z / z^b) (((a:ℝ)-b)*(1/m + t)) := by
  have ha := H.exact (h.ground a) h.leading
  have hh := ha.mul (H.parameter.pow a)
  let u : ℝ := ((a:ℝ)-b)/m + a*t
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr h.positive
  have hr : W.high (∑ i ∈ p.support.erase a, p.coeff i * z^i) (u + 1/m) := by
    apply W.sum
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have hl : a+1 ≤ i := by
      have hl : ¬ i < a := fun his => (mem_support_iff.mp hi) (X_pow_dvd_iff.mp h.order i his)
      omega
    have hv : (a:ℝ)+1 ≤ i := by exact_mod_cast hl
    have hu := H.extension _ (h.ground i) _ (h.slope i)
    apply W.lower (W.mul hu (H.parameter.pow i).high)
    dsimp only [u]
    have hd := div_le_div_of_nonneg_right (show (a:ℝ)+1-b ≤ i-b by linarith) hm.le
    have ht := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ i by linarith) H.nonneg
    rw [show ((a:ℝ)-b)/m + a*t + 1/m = ((a:ℝ)+1-b)/m + a*t by ring]
    exact add_le_add hd ht
  have he : W.Exact (p.eval z) u := by
    rw [eval_eq_sum]
    unfold Polynomial.sum
    rw [← add_sum_erase _ _ (mem_support_iff.mpr h.leading.nz)]
    exact hh.add_more hr (lt_add_of_pos_right _ (by positivity))
  rw [div_eq_mul_inv,show ((a:ℝ)-b)*(1/m+t) = u + -(b*t) by dsimp only [u]; ring]
  exact he.mul (H.parameter.pow b).inv

theorem Motion.displacement (M : Motion R γ) (H : Depth D W A z t)
    {l : ℕ} (hf : X^l ∣ M.table) : W.high (M.move.eval z) (l*t) := by
  rw [eval_eq_sum]
  unfold Polynomial.sum
  apply W.sum
  intro i hi
  have hl : l ≤ i := le_of_not_gt fun h =>
    mem_support_iff.mp hi (X_pow_dvd_iff.mp (M.frozen hf) _ h)
  have he := H.extension _ (M.integral_move.mem i) _ (M.integral_move.high i)
  exact W.lower (W.mul he (H.parameter.pow i).high)
    (by rw [zero_add]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) H.nonneg)

end BeyondBox.FibreFamily
