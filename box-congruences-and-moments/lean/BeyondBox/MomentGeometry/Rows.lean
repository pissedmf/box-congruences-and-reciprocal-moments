module

public import BeyondBox.MomentGeometry.Rates

/-!
# Base contact and the displacement in a cleared equation
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Expansion BoxMoments.Scaling BoxMoments.Systems
open scoped Classical

namespace BeyondBox.MomentGeometry.Contact

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {L : Type} [Field L]
  {D : Scale L} {x p : ι → L[X]} {c : Entries Λ → L[X]} {a m : ℕ} {d : Λ → ℕ}
  {θ r v : ℝ}

/-- Only the difference from the original row is required to vanish
above the original contact. The original row can have exact order m. -/
structure Rows (D : Scale L) (a m : ℕ) (θ : ℝ) (d : Λ → ℕ)
    (c : Entries Λ → L[X]) (x p : ι → L[X]) : Prop where
  supported : ∀ j e : Λ, d j < ∑ i, e.val i → c (j,e) = 0
  coeffs : ∀ l n, D.high ((c l).coeff n) 0
  base : ∀ i n, D.high ((x i).coeff n) 0
  move : ∀ i n, D.high ((p i).coeff n) (-1)
  original : ∀ j n, n < m + a * (Cluster.degree Λ + 1) → (row (X^a) c j x).coeff n = 0
  extra : ∀ j n, n < (m + extras θ (d j) m) + a * (Cluster.degree Λ + 1) →
    (row (X^a) c j (x+p) - row (X^a) c j x).coeff n = 0

theorem Rows.bound (H : Rows D a m θ d c x p) {s : ℝ} (hs : 0 ≤ s)
    (y : ι → L[X]) (hy : ∀ i n, D.high ((y i).coeff n) (-s)) (j : Λ) (n : ℕ) :
    D.high ((row (X^a) c j y).coeff n) (-(d j * s)) := by
  let f : L[X] →+* PowerSeries L := Polynomial.coeToPowerSeries.ringHom
  have hx : D.series.high (f (X^a)) 0 := by
    refine polynomial_order fun l => ?_
    rw [coeff_X_pow]
    split
    · exact D.one
    exact D.zero _
  have hb : D.series.high (f (row (X^a) c j y)) (-(d j * s)) := by
    rw [map_row]
    refine D.series.sum fun e _ => ?_
    by_cases he : d j < ∑ i, e.val i
    · rw [Function.comp_apply,H.supported j e he,map_zero,zero_mul,zero_mul]
      exact D.series.zero _
    have ht := D.series.prod (I := univ) fun i _ =>
      D.series.pow (e.val i) (show D.series.high (f (y i)) (-s) from polynomial_order (hy i))
    simp only [mul_neg,sum_neg_distrib,← sum_mul,← Nat.cast_sum] at ht
    have hc : D.series.high (f (c (j,e))) 0 := polynomial_order (H.coeffs _)
    refine D.series.lower (D.series.mul (D.series.mul hc ht) (D.series.pow _ hx)) ?_
    simp only [mul_zero,add_zero,zero_add,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt he)) hs
  rw [← coeff_coe]
  exact hb n

theorem Rows.regular (H : Rows D a m θ d c x p) (j : Λ) (n : ℕ) :
    D.high ((row (X^a) c j x).coeff n) 0 := by
  simpa only [mul_zero,neg_zero] using H.bound le_rfl x
    (fun i l => by simpa only [neg_zero] using H.base i l) j n

theorem Rows.difference (H : Rows D a m θ d c x p) (j : Λ) (n : ℕ) :
    D.high ((row (X^a) c j (x+p) - row (X^a) c j x).coeff n) (-(d j : ℝ)) := by
  rw [coeff_sub]
  refine D.sub ?_ (D.lower (H.regular j n) (by simp))
  have h (i l) : D.high (((x+p) i).coeff l) (-1) := by
    rw [Pi.add_apply,coeff_add]
    exact D.add (D.lower (H.base i l) (by norm_num)) (H.move i l)
  simpa only [mul_one] using H.bound zero_le_one (x+p) h j n

theorem Rows.expansion (H : Rows D a m θ d c x p) (hr : Rates θ r v) (hm : 0 < m)
    {w : PowerSeries L} {z t : L} (ht : D.Exact t (r / m)) (hz : D.high z 0)
    (hw : D.series.high w 0) (he : shift z X * w = 1) :
    Cluster.Expansion D.toGauge (interpret w z t a ∘ c) (interpret w z t a ∘ x)
      (interpret w z t a ∘ p) (r / m * a) (r - 1 / θ) := by
  have hs := div_pos hr.rpos (Nat.cast_pos.mpr hm)
  have aux (q : L[X]) (hq : ∀ n, D.high (q.coeff n) 0) :
      D.series.high (interpret w z t a q) (-(r / m * a)) := by
    exact D.series.lower (interpret_high (s := 0) hw hz ht hs.le hq (by simp))
      (by push_cast; linarith)
  refine ⟨by positivity,fun l => aux _ (H.coeffs l),fun i => aux _ (H.base i),?_⟩
  intro j
  have hadd : (interpret w z t a ∘ x) + (interpret w z t a ∘ p) =
      interpret w z t a ∘ (x+p) := by
    funext i
    simp only [Function.comp_apply,Pi.add_apply,interpret_add]
  rw [hadd,← interpret_row he ht.nz]
  let U := row (X^a) c j x
  let V := row (X^a) c j (x+p)
  rw [show row (X^a) c j (x+p) = (V - U) + U from (sub_add_cancel V U).symm,interpret_add]
  refine D.series.add (D.series.lower
    (interpret_high hw hz ht hs.le (H.difference j) (H.extra j)) ?_)
    (D.series.lower (interpret_high hw hz ht hs.le (H.regular j) (H.original j)) ?_)
  · rw [Nat.cast_add,add_sub_cancel_right,Nat.cast_add]
    exact hr.order hm _
  rw [Nat.cast_add,add_sub_cancel_right,zero_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  exact sub_le_self _ (div_nonneg zero_le_one hr.pos.le)

end BeyondBox.MomentGeometry.Contact
