module

public import BeyondBox.DivisorProfile.Bands

/-!
# Uniform reconstruction from the dyadic series
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

theorem cut_succ (k : ℕ) {F : ℝ → ℂ} (hF : Continuous F) (x : ℝ) :
    cut (k+1) F x = cut k F x + band k F x := by
  have hd : Disjoint (lowSet k) (bandSet k) :=
    Set.disjoint_left.2 fun _ ha hb => (not_lt_of_ge ((mem_lowSet _).1 ha)) hb.1
  have hu : lowSet (k+1) = lowSet k ∪ bandSet k := by
    ext t
    simp only [Set.mem_union, mem_lowSet, bandSet, Set.mem_ofPred_eq]
    have h : (2 : ℝ)^k ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    grind
  have hc : Continuous fun t => F t * phase (t*x) := by fun_prop
  unfold cut band
  rw [hu]
  exact setIntegral_union hd (bandSet_meas k) hc.integrableOn_Icc
    (hc.integrableOn_Icc.mono_set (bandSet_sub k))

def reconstruct (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  cut 0 F x + ∑' j : ℕ, band j F x

def profile (F : ℝ → ℂ) (x : ℝ) := (reconstruct F x).re

def Good (k : ℕ) (ε : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ m : ℕ, ∑ j ∈ Ico k m, bandNorm j F ≤ ε

theorem cut_diff {k m : ℕ} (hkm : k ≤ m) {F : ℝ → ℂ} (hF : Continuous F) (x : ℝ) :
    cut m F x - cut k F x = ∑ j ∈ Ico k m, band j F x := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [sum_Ico_succ_top h, ← ih, cut_succ m hF]
    abel

theorem norm_cut_diff {k m : ℕ} (hkm : k ≤ m) {F : ℝ → ℂ} (hF : Continuous F) (x : ℝ) :
    ‖cut m F x - cut k F x‖ ≤ ∑ j ∈ Ico k m, bandNorm j F := by
  rw [cut_diff hkm hF]
  exact (norm_sum_le ..).trans (sum_le_sum fun j _ => norm_band_le_bandNorm j hF x)

theorem Good.summable {k : ℕ} {ε : ℝ} {F : ℝ → ℂ} (h : Good k ε F) :
    Summable (fun j => bandNorm j F) := by
  refine summable_of_sum_range_le (c := (∑ j ∈ range k, bandNorm j F) + ε)
    (fun j => bandNorm_nonneg j F) ?_
  intro m
  rcases le_total k m with hkm | hmk
  · rw [← sum_range_add_sum_Ico _ hkm]
    exact add_le_add_right (h m) _
  · have he : 0 ≤ ε := by simpa using h k
    exact (sum_le_sum_of_subset_of_nonneg (range_mono hmk) fun j _ _ =>
      bandNorm_nonneg j F).trans (le_add_of_nonneg_right he)

theorem cut_tendsto {F : ℝ → ℂ} (hF : Continuous F)
    (hs : Summable fun j => bandNorm j F) (x : ℝ) :
    Tendsto (fun m => cut m F x) atTop (𝓝 (reconstruct F x)) := by
  have ht : Summable fun j => band j F x :=
    hs.of_norm_bounded (fun j => norm_band_le_bandNorm j hF x)
  refine (tendsto_const_nhds (x := cut 0 F x) |>.add ht.hasSum.tendsto_sum_nat).congr' ?_
  filter_upwards with m
  have h := cut_diff (Nat.zero_le m) hF x
  simpa [Nat.Ico_zero_eq_range, add_comm] using (eq_sub_iff_add_eq.mp h.symm)

theorem Good.close {k : ℕ} {ε : ℝ} {F : ℝ → ℂ} (h : Good k ε F) (hF : Continuous F)
    (x : ℝ) : ‖reconstruct F x - cut k F x‖ ≤ ε := by
  refine le_of_tendsto ((cut_tendsto hF h.summable x).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  exact (norm_cut_diff hm hF x).trans (h m)

theorem continuous_band (j : ℕ) {F : ℝ → ℂ} (hF : Continuous F) : Continuous (band j F) := by
  have h : band j F = fun x => cut (j+1) F x - cut j F x := by
    ext1 x
    rw [cut_succ j hF, add_sub_cancel_left]
  rw [h]
  exact (continuous_cut _ hF).sub (continuous_cut _ hF)

theorem continuous_reconstruct {F : ℝ → ℂ} (hF : Continuous F)
    (hs : Summable fun j => bandNorm j F) : Continuous (reconstruct F) := by
  unfold reconstruct
  exact (continuous_cut 0 hF).add (continuous_tsum (fun j => continuous_band j hF)
    hs fun j x => norm_band_le_bandNorm j hF x)

theorem continuous_profile {F : ℝ → ℂ} (hF : Continuous F)
    (hs : Summable fun j => bandNorm j F) : Continuous (profile F) :=
  (continuous_reconstruct hF hs).re

end BeyondBox.DivisorProfile
