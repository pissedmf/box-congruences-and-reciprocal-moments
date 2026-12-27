module

public import BeyondBox.TwistAsymptotic.Cusp
public import BeyondBox.TwistAsymptotic.Volume
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite positive archimedean area of the binary quartic
-/

@[expose] public section

noncomputable section

open Set MeasureTheory ENNReal
open scoped Classical

namespace BeyondBox.TwistAsymptotic

namespace Cusp

def strip (r : Option ℝ) (H δ : ℝ) : Set (ℝ × ℝ) :=
  match r with
  | none => Icc (-H) H ×ˢ Icc (-δ) δ
  | some a => {p | p.2 ∈ Icc (-H) H ∧ |p.1 - a * p.2| ≤ δ}

theorem strip_volume (r : Option ℝ) {H δ : ℝ} (hh : 0 < H) (hd : 0 < δ) :
    volume (strip r H δ) = ENNReal.ofReal (4 * H * δ) := by
  cases r with
  | none =>
    rw [strip, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  | some a =>
    have hm : MeasurableSet (strip (some a) H δ) := by
      change MeasurableSet (((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Icc (-H) H) ∩
        {p : ℝ × ℝ | |p.1 - a * p.2| ≤ δ})
      exact (measurable_snd measurableSet_Icc).inter (measurableSet_le (by fun_prop) measurable_const)
    have hf (y : ℝ) : volume ((fun x => (x, y)) ⁻¹' strip (some a) H δ) =
        (Icc (-H) H).indicator (fun _ => ENNReal.ofReal (2 * δ)) y := by
      by_cases hy : y ∈ Icc (-H) H
      · have he : ((fun x => (x, y)) ⁻¹' strip (some a) H δ) = Icc (a * y - δ) (a * y + δ) := by
          ext x
          change y ∈ Icc (-H) H ∧ |x - a * y| ≤ δ ↔ _
          rw [and_iff_right hy, abs_le, mem_Icc]
          constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
        rw [he, Real.volume_Icc, indicator_of_mem hy]
        congr 1
        ring
      · have he : ((fun x => (x, y)) ⁻¹' strip (some a) H δ) = ∅ := by
          ext x
          exact iff_of_false (fun h => hy h.1) (notMem_empty _)
        rw [he, measure_empty, indicator_of_notMem hy]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
    simp_rw [hf]
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

def tail (r : Option ℝ) (C : ℝ) :=
  ⋃ n : ℕ, strip r (2 ^ (n + 1)) (C / (2 ^ n) ^ 3)

theorem tail_finite (r : Option ℝ) {C : ℝ} (hc : 0 < C) : volume (tail r C) < ∞ := by
  apply lt_of_le_of_lt (measure_iUnion_le _)
  let f : ℕ → ℝ := fun n => (8 * C) * (1 / 4 : ℝ) ^ n
  have he (n : ℕ) : volume (strip r (2 ^ (n + 1)) (C / (2 ^ n) ^ 3)) =
      ENNReal.ofReal (f n) := by
    rw [strip_volume _ (by positivity) (by positivity)]
    congr 1
    unfold f
    rw [pow_succ, div_pow, one_pow, show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num]
    field_simp
    norm_num
  have hs : Summable f := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).mul_left _
  rw [tsum_congr he, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold f; positivity) hs]
  exact ENNReal.ofReal_lt_top

theorem mem_tail {A B : ℤ} {r : Option ℝ} {C : ℝ} {z : ℝ × ℝ}
    (hc : 0 < C) (hz : 1 ≤ ‖z‖) (hq : |realQ A B z| ≤ 1)
    (hl : |lin r (‖z‖⁻¹ • z)| ≤ C * |realQ A B (‖z‖⁻¹ • z)|) : z ∈ tail r C := by
  obtain ⟨n, hn, hu⟩ := exists_nat_pow_near hz (by norm_num : (1 : ℝ) < 2)
  have hp : 0 < ‖z‖ := by linarith
  rw [lin_scale, realQ_scale, abs_mul, abs_mul, abs_pow,
    abs_of_pos (inv_pos.mpr hp)] at hl
  have hlin : |lin r z| ≤ C / (2 ^ n) ^ 3 := by
    calc
      _ ≤ C * |realQ A B z| / ‖z‖ ^ 3 := by
        field_simp at hl ⊢
        exact hl
      _ ≤ _ := div_le_div₀ hc.le (by simpa using mul_le_mul_of_nonneg_left hq hc.le)
        (by positivity) (pow_le_pow_left₀ (by positivity) hn 3)
  refine mem_iUnion.mpr ⟨n, ?_⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hu
  cases r with
  | none => exact ⟨abs_le.mp ((max_le_iff.mp hu.le).1), abs_le.mp hlin⟩
  | some a => exact ⟨abs_le.mp ((max_le_iff.mp hu.le).2), hlin⟩

end Cusp

def quarticDomain (A B : ℤ) := {z | realQ A B z ∈ Ioc (0 : ℝ) 1}

theorem realQ_finite {A B : ℤ} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    volume (quarticDomain A B) ≠ ∞ := by
  obtain ⟨F, hp, hc⟩ := Cusp.cover h
  let T := fun b : Option ℝ × ℝ => Cusp.tail b.1 b.2
  have ht : volume (⋃ b ∈ (F : Set (Option ℝ × ℝ)), T b) < ∞ :=
    measure_biUnion_lt_top F.finite_toSet (fun b hb => Cusp.tail_finite b.1 (hp b hb))
  have hf := (isCompact_closedBall (0 : ℝ × ℝ) 1).measure_lt_top (μ := volume)
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono ?_)
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, ht⟩))
  intro z hz
  by_cases hn : ‖z‖ ≤ 1
  · exact Or.inl (by simpa using hn)
  have hn' := lt_of_not_ge hn
  have hnz : ‖z‖ ≠ 0 := ne_of_gt (one_pos.trans hn')
  have hs : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnz]
  obtain ⟨b, hb, hl⟩ := hc _ hs
  have hq : |realQ A B z| ≤ 1 := by rw [abs_of_pos hz.1]; exact hz.2
  exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, Cusp.mem_tail (hp b hb) hn'.le hq hl⟩)

theorem realQ_positive {A B : ℤ} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    0 < volume.real (quarticDomain A B) := by
  let U := {z | realQ A B z ∈ Ioo (0 : ℝ) 1}
  have ho : IsOpen U := isOpen_Ioo.preimage (realQ_continuous A B)
  have hne : U.Nonempty := by
    obtain ⟨x, δ, hd, hδ, ht⟩ := tube_exists A B (α := 0) (c := 1) le_rfl one_pos
    let r := δ / 4
    let s := 1 + δ / 2
    have hr : r ∈ Ioo 0 δ := by unfold r; constructor <;> linarith
    have hs : s ∈ Ioo 1 (1 + δ) := by unfold s; constructor <;> linarith
    obtain ⟨hu, _, hz, hz', _⟩ := ht (x + δ / 2) s s r
      (by constructor <;> linarith) hs hs hr
    let t := r * (x + δ / 2)
    let u := r ^ 2 * s
    let v := s / r ^ 3
    change 0 < u at hu
    have hu' : u < 1 := by
      have hr' : r < 1 / 2 := by unfold r; linarith
      have hr'' := pow_le_pow_left₀ hr.1.le hr'.le 2
      exact lt_of_le_of_lt (mul_le_mul hr'' (show s ≤ 2 by linarith [hs.2])
        (by linarith [hs.1]) (by positivity)) (by norm_num)
    have he : realQ A B (t, u ^ 2 * v) = u ^ 2 * heightZ A B t u v := by
      unfold realQ realG heightZ
      dsimp
      ring
    refine ⟨(t, u ^ 2 * v), ?_⟩
    change realQ A B _ ∈ Ioo (0 : ℝ) 1
    rw [he, mem_Ioo]
    exact ⟨mul_pos (pow_pos hu 2) hz, (mul_le_of_le_one_right (sq_nonneg u) hz').trans_lt
      (by nlinarith only [hu', mul_pos hu (sub_pos.mpr hu')] : u ^ 2 < 1)⟩
  have hsub : U ⊆ quarticDomain A B := fun _ hx => ⟨hx.1, hx.2.le⟩
  exact ENNReal.toReal_pos ((ho.measure_pos volume hne).trans_le (measure_mono hsub)).ne'
    (realQ_finite h)

end BeyondBox.TwistAsymptotic
