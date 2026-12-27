module

public import BeyondBox.BilliardLaw.Basic
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rational dilates of a positive-measure set are conull
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory Metric
open scoped ENNReal Topology

/-- Positive rational dilates of a set. -/
def dilates (S : Set ℝ) : Set ℝ :=
  {β | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ α ∈ S, β = ((a : ℝ) / b) * α}

private theorem ratio_choice {α β r : ℝ} (ha : 0 < α) (hb : 0 < β) (hr : 0 < r) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      α / β ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ α / β + (α / β) * r / β := by
  let d := (α / β) * r / β
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨b,hb'⟩ := exists_nat_gt (1 / d)
  have hb₀ : 0 < (b : ℝ) := lt_trans (by positivity) hb'
  let x := (α / β) * b
  have hx : 0 < x := by unfold x; positivity
  refine ⟨⌈x⌉₊,b, Nat.ceil_pos.mpr hx, by exact_mod_cast hb₀,
    (le_div_iff₀ hb₀).mpr (Nat.le_ceil x), (div_le_iff₀ hb₀).mpr ?_⟩
  have hbd := (div_lt_iff₀ hd).mp hb'
  change (⌈x⌉₊ : ℝ) ≤ (α / β + d) * b
  rw [add_mul]
  exact (Nat.ceil_lt_add_one hx.le).le.trans (add_le_add_right (by linarith) _)

private theorem ratio_shift {α β : ℝ} (ha : 0 < α) (hb : 0 < β) :
    ∃ q : ℝ → ℝ, Tendsto (fun r => q r * r) (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < q r ∧ α ∈ closedBall (q r * β) (q r * r) ∧
        ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ q r = (a : ℝ) / b := by
  choose! a b h₁ h₂ h₃ h₄ using fun r hr => ratio_choice ha hb (r := r) hr
  let q := fun r => (a r : ℝ) / b r
  have hpos (r : ℝ) (hr : 0 < r) : 0 < q r := (div_pos ha hb).trans_le (h₃ r hr)
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto q (𝓝[>] 0) (𝓝 (α / β)) := by
    have hlow : ∀ᶠ r in 𝓝[>] (0 : ℝ), α / β ≤ q r :=
      by filter_upwards [self_mem_nhdsWithin] with r hr using h₃ r hr
    have hhigh : ∀ᶠ r in 𝓝[>] (0 : ℝ), q r ≤ α / β + α / β * r / β :=
      by filter_upwards [self_mem_nhdsWithin] with r hr using h₄ r hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ hlow hhigh
    simpa using (tendsto_const_nhds (x := α / β)).add
      (((tendsto_const_nhds (x := α / β)).mul
        hid).div_const β)
  refine ⟨q, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa using hlim.mul hid
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos (hpos r hr) hr
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine ⟨hpos r hr, ?_, a r, b r, h₁ r hr, h₂ r hr, rfl⟩
    change 0 < r at hr
    have h₇ : α / β ≤ q r := h₃ r hr
    have h₅ : α ≤ q r * β := (div_le_iff₀ hb).mp (h₃ r hr)
    have h₆ : q r * β ≤ α + (α / β) * r := by
      have h := mul_le_mul_of_nonneg_right (h₄ r hr) hb.le
      rwa [add_mul, div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at h
    rw [mem_closedBall, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₅)]
    linarith [mul_le_mul_of_nonneg_right h₇ hr.le]

private theorem dense_point {S : Set ℝ} (hS : volume S ≠ 0) :
    ∃ x ∈ S, ∀ w δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝[>] 0) →
      (∀ᶠ r in 𝓝[>] (0 : ℝ), x ∈ closedBall (w r) (δ r)) →
      Tendsto (fun r => volume.real (S ∩ closedBall (w r) (δ r)) /
        volume.real (closedBall (w r) (δ r))) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨x,hx,h⟩ : ∃ x ∈ S, ∀ {ι : Type} {l : Filter ι} (w δ : ι → ℝ),
      Tendsto δ l (𝓝[>] 0) → (∀ᶠ r in l, x ∈ closedBall (w r) (1 * δ r)) →
      Tendsto (fun r => volume (S ∩ closedBall (w r) (δ r)) /
        volume (closedBall (w r) (δ r))) l (𝓝 1) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hS
      (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S 1)
  refine ⟨x,hx,?_⟩
  intro w δ hδ hmem
  have ht := h w δ hδ (by simpa only [one_mul] using hmem)
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, measureReal_def]
    using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht

private theorem density_exclusion {S T : Set ℝ} (hm : MeasurableSet S)
    {β q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hex : ∀ x ∈ T, q * x ∉ S) :
    volume.real (S ∩ closedBall (q * β) (q * r)) /
      volume.real (closedBall (q * β) (q * r)) +
    volume.real (T ∩ closedBall β r) / volume.real (closedBall β r) ≤ 1 := by
  let A := closedBall (q * β) (q * r)
  let B := closedBall β r
  let P := (q * ·) ⁻¹' (S ∩ A)
  have hp : P ⊆ B := by
    intro x hx
    have h : q * x ∈ A := hx.2
    rw [show A = closedBall (q * β) (q * r) from rfl, mem_closedBall, Real.dist_eq,
      ← mul_sub, abs_mul, abs_of_pos hq] at h
    exact mem_closedBall.mpr (by rw [Real.dist_eq]; exact le_of_mul_le_mul_left h hq)
  have hd : Disjoint P (T ∩ B) := Set.disjoint_left.mpr fun x hx ht => hex x ht.1 hx.1
  have hp' : MeasurableSet P :=
    (hm.inter measurableSet_closedBall).preimage (measurable_const.mul measurable_id)
  have hb : volume B ≠ ⊤ := (isCompact_closedBall β r).measure_lt_top.ne
  have h := measureReal_mono (Set.union_subset hp (Set.inter_subset_right (s := T))) hb
  rw [measureReal_union' hd hp' (measure_ne_top_of_subset hp hb)
    (measure_ne_top_of_subset Set.inter_subset_right hb)] at h
  have hP : volume.real P = q⁻¹ * volume.real (S ∩ A) := by
    rw [measureReal_def, Real.volume_preimage_mul_left hq.ne', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hq)]
    rfl
  have hB : volume.real B = 2 * r := Real.volume_real_closedBall hr.le
  rw [hP,hB] at h
  change volume.real (S ∩ A) / volume.real (closedBall (q * β) (q * r)) +
    volume.real (T ∩ B) / volume.real B ≤ 1
  rw [Real.volume_real_closedBall (mul_pos hq hr).le,hB]
  field_simp at h ⊢
  linarith

/-- Density points of two positive sets force a rational dilate to meet
both. This directly proves the required full-measure assertion. -/
theorem ae_dilates {S : Set ℝ} (hs : S ⊆ Set.Ioi 0) (hm : MeasurableSet S)
    (hv : 0 < volume S) : ∀ᵐ β : ℝ, 0 < β → β ∈ dilates S := by
  rw [ae_iff]
  by_contra hn
  let T := {β | ¬ (0 < β → β ∈ dilates S)}
  obtain ⟨α,hα,ha⟩ := dense_point hv.ne'
  obtain ⟨β,hβ,hb⟩ := dense_point (S := T) hn
  obtain ⟨hb₀,hb'⟩ := not_imp.mp hβ
  obtain ⟨q,hq,hq'⟩ := ratio_shift (hs hα) hb₀
  have h₁ := ha (fun r => q r * β) (fun r => q r * r) hq (hq'.mono fun _ h => h.2.1)
  have h₂ := hb (fun _ => β) (fun r => r) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr using mem_closedBall_self (le_of_lt hr))
  have hbad : (1 : ℝ) + 1 ≤ 1 := by
    refine le_of_tendsto (h₁.add h₂) ?_
    filter_upwards [self_mem_nhdsWithin,hq'] with r hr hh
    obtain ⟨hp,_,a,b,ha,hb,he⟩ := hh
    refine density_exclusion hm hp hr ?_
    intro x hx h
    apply (not_imp.mp hx).2
    refine ⟨b,a,hb,ha,q r * x,h,?_⟩
    rw [he]
    field_simp
  linarith

end BeyondBox.BilliardLaw
