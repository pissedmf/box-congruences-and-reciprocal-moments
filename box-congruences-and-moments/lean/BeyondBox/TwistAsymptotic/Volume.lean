module

public import BeyondBox.TwistAsymptotic.Tube
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Divergence of the unrestricted three-dimensional volume
-/

@[expose] public section

noncomputable section

open Set MeasureTheory ENNReal
open scoped Classical

namespace BeyondBox.TwistAsymptotic

private def box (x δ r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (r * x) (r * (x + δ)) ×ˢ Ioo (r ^ 2) (r ^ 2 * (1 + δ)) ×ˢ
    Ioo (1 / r ^ 3) ((1 + δ) / r ^ 3)

private theorem box_subset {x₀ δ r : ℝ} (hr : 0 < r) {T : Set (ℝ × ℝ × ℝ)}
    (h : ∀ x s z : ℝ, x ∈ Ioo x₀ (x₀ + δ) → s ∈ Ioo 1 (1 + δ) →
      z ∈ Ioo 1 (1 + δ) → (r * x, r ^ 2 * s, z / r ^ 3) ∈ T) :
    box x₀ δ r ⊆ T := by
  rintro ⟨t, u, v⟩ ⟨⟨ht, ht'⟩, ⟨hu, hu'⟩, hv, hv'⟩
  have hr₂ := pow_pos hr 2
  have hr₃ := pow_pos hr 3
  have h₁ : t / r ∈ Ioo x₀ (x₀ + δ) :=
    ⟨(lt_div_iff₀ hr).2 (by rw [mul_comm]; exact ht),
      (div_lt_iff₀ hr).2 (by rw [mul_comm]; exact ht')⟩
  have h₂ : u / r ^ 2 ∈ Ioo 1 (1 + δ) :=
    ⟨(lt_div_iff₀ hr₂).2 (by rw [one_mul]; exact hu),
      (div_lt_iff₀ hr₂).2 (by rw [mul_comm]; exact hu')⟩
  have h₃ : v * r ^ 3 ∈ Ioo 1 (1 + δ) :=
    ⟨(div_lt_iff₀ hr₃).1 hv, (lt_div_iff₀ hr₃).1 hv'⟩
  simpa only [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr₂.ne', mul_div_cancel_right₀ _ hr₃.ne']
    using h _ _ _ h₁ h₂ h₃

private theorem box_volume (x : ℝ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    volume (box x δ r) = ENNReal.ofReal (δ ^ 3) := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    show r * (x + δ) - r * x = r * δ by ring,
    show r ^ 2 * (1 + δ) - r ^ 2 = r ^ 2 * δ by ring,
    show (1 + δ) / r ^ 3 - 1 / r ^ 3 = δ / r ^ 3 by ring,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ 2 * δ),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ r * δ)]
  congr 1
  field_simp

private theorem box_disjoint (x : ℝ) {δ r s : ℝ} (hd : δ ≤ 1)
    (hs : 0 < s) (h : 2 * s ≤ r) : Disjoint (box x δ r) (box x δ s) := by
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  have hl : r ^ 2 < p.2.1 := hp.2.1.1
  have hu : p.2.1 < s ^ 2 * (1 + δ) := hq.2.1.2
  have he : (2 * s) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hd)]

/-- Petit's unrestricted volume in arXiv:2004.02500v3, Section 3.3,
is infinite. Each disjoint box has the same positive Lebesgue measure. -/
theorem proposed_volume_infinite (A B : ℝ) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c) :
    volume (proposedRegion A B α c) = ∞ := by
  obtain ⟨x, δ, hδ, hd, ht⟩ := tube_exists A B hα hc
  let r := fun n : ℕ => (δ / 2) / 2 ^ n
  let f := fun n : ℕ => box x δ (r n)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hsmall (n : ℕ) : r n < δ := by
    have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    exact lt_of_le_of_lt (div_le_self (by positivity) hpow) (by linarith)
  have hsep {n m : ℕ} (hn : n < m) : 2 * r m ≤ r n := by
    have hpow : (2 : ℝ) ^ (n + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hn
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ δ / 2 by positivity)
      (by positivity : (0 : ℝ) < 2 ^ (n + 1)) hpow
    calc
      _ ≤ 2 * (δ / 2 / 2 ^ (n + 1)) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = _ := by unfold r; rw [pow_succ]; ring
  have hdis : Pairwise fun n m => Disjoint (f n) (f m) := by
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact box_disjoint x hd (hr m) (hsep h)
    · exact (box_disjoint x hd (hr n) (hsep h)).symm
  have hmeas (n : ℕ) : MeasurableSet (f n) :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hsub : (⋃ n, f n) ⊆ proposedRegion A B α c := by
    apply iUnion_subset
    intro n
    exact box_subset (hr n) fun a b z ha hb hz => ht a b z _ ha hb hz ⟨hr n, hsmall n⟩
  have hvol (n : ℕ) : volume (f n) = ENNReal.ofReal (δ ^ 3) := box_volume x hδ (hr n)
  apply top_unique
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_iUnion hdis hmeas, tsum_congr hvol,
    ENNReal.tsum_const_eq_top_of_ne_zero (by positivity : ENNReal.ofReal (δ ^ 3) ≠ 0)]

end BeyondBox.TwistAsymptotic
