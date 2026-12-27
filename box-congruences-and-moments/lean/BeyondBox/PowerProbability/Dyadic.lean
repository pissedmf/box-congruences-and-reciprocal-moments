module

public import BeyondBox.PowerProbability.Witness
public import BeyondBox.UniformLittlewood.Supported
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Summability of target failures and almost sure dyadic control
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric Filter BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

open scoped Topology

theorem from_window {S : Set ℕ} {r : ℕ} {Q Y u : ℝ} {x : UnitAddCircle}
    (h : x ∉ bad S r Y u) (hu : 0 < u)
    (hY : 1 ≤ Y) (hQ : Y ≤ Q) (hQ' : Q < 2 * Y) :
    supportedWorst S Q x ≤ 2 * r * u := by
  refine supportedWorst_le fun γ => ?_
  obtain ⟨n, ⟨hn, hnS, hnY, hnY'⟩, hd⟩ := near_hit h γ
  have hQ₀ := zero_lt_one.trans_le (hY.trans hQ)
  refine (supportedU_le hn (hnY.trans hQ) hnS).trans ?_
  refine (mul_le_mul_of_nonneg_left hd.le (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hu.le
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
  linarith

def width (A : ℝ) (l : ℕ) := A * Real.log l / l

theorem width_range {A : ℝ} (hA : 0 < A) :
    ∀ᶠ l : ℕ in atTop, 0 < (l : ℝ) ∧ 1 / (l : ℝ) ≤ width A l ∧ width A l ≤ 1 := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := (Real.tendsto_log_atTop.comp ht).const_mul_atTop hA
  have hu : Tendsto (width A) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul A
    change Tendsto (fun l : ℕ => A * Real.log l / l) atTop (𝓝 0)
    simpa only [Function.comp_def, Pi.div_apply, id_eq, ← mul_div_assoc, mul_zero] using h
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hlog.eventually
    (eventually_ge_atTop 1), hu.eventually (gt_mem_nhds zero_lt_one)] with l hl h₁ h₂
  exact ⟨hl, div_le_div_of_nonneg_right h₁ hl.le, h₂.le⟩

private theorem dyadic_decay {a A C : ℝ} {d l : ℕ} (hC : 0 < C)
    (hA : a * A * Real.log 2 = (d : ℝ) + 2)
    (hl : (0 : ℝ) < l) (hw : 1 / (l : ℝ) ≤ width A l) :
    C / (width A l)^d * Real.exp (-a * width A l * Real.log (2^l)) ≤
      C * (1 / (l : ℝ)^2) := by
  have he : -a * width A l * Real.log (2^l) = -((↑(d+2 : ℕ) : ℝ) * Real.log l) := by
    rw [width, Real.log_pow, Nat.cast_add, Nat.cast_ofNat, ← hA]
    field_simp
  rw [he, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hl]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hw d)) (by positivity)).trans_eq ?_
  rw [pow_add, div_pow, one_pow]
  field_simp

private theorem ae_avoid {E : ℕ → Set UnitAddCircle} {f : ℕ → ℝ}
    (hf : Summable f) (h : ∀ᶠ l in atTop, volume.real (E l) ≤ f l) :
    ∀ᵐ x : UnitAddCircle, ∀ᶠ l in atTop, x ∉ E l := by
  have he : Summable (fun l => volume.real (E l)) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
      (fun _ => measureReal_nonneg) (fun j => hN (j+N) (by omega)) ((summable_nat_add_iff N).mpr hf))
  have hs : ∑' l, volume (E l) ≠ ⊤ := by
    have hne := ENNReal.ofReal_ne_top (r := ∑' l, volume.real (E l))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) he] at hne
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hne
  exact ae_eventually_notMem hs

theorem lift_circle_ae {P : UnitAddCircle → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ x : ℝ, P x := by
  have he (k : ℤ) : ∀ᵐ x : ℝ, x ∈ Set.Ioc (k : ℝ) (k + 1) → P x := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    exact (UnitAddCircle.measurePreserving_mk k).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr he] with x hx
  refine hx (⌈x⌉ - 1) ?_
  rw [Set.mem_Ioc, Int.cast_sub, Int.cast_one]
  exact ⟨by linarith [Int.ceil_lt_add_one x], by linarith [Int.le_ceil x]⟩

theorem dyadic_ae {s : Finset ℕ} {r : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hs' : s.Nonempty) (hr : Nat.Prime r) (hr' : r ∉ s) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ x : ℝ, ∀ᶠ l in atTop,
      (x : UnitAddCircle) ∉ bad (insert r s : Finset ℕ) r (2^l) (2 * width A l ^ s.card) := by
  obtain ⟨a, C, ha, hC, h⟩ := bad_estimate hs hs' hr hr'
  let A := ((s.card : ℝ) + 2) / (a * Real.log 2)
  have hA : 0 < A := by unfold A; positivity
  have hA' : a * A * Real.log 2 = (s.card : ℝ) + 2 := by
    unfold A
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
  refine ⟨A, hA, lift_circle_ae (ae_avoid
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left C) ?_)⟩
  filter_upwards [width_range hA] with l hl
  have hp := hl.1
  exact (h _ _ (one_le_pow₀ (by norm_num)) ((by positivity : 0 < 1 / (l : ℝ)).trans_le
    hl.2.1) hl.2.2).trans (dyadic_decay hC hA' hl.1 hl.2.1)

end BeyondBox.PowerProbability
