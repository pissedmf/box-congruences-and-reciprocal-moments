module

public import BeyondBox.SelbergArc.Variance

/-!
# Uniform convergence at every center below the two power thresholds
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SelbergArc

open Filter Real Pairs.Size Pairs.Variance MovingDimension FrequencyWeights
open scoped Topology

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ} {μ t d c A K a b : ℝ}

/-- Uniform direct estimate for all arcs with reciprocal length at most `K*N^t`.
Only the lower quadratic growth bound for the list size is used. -/
theorem FirstMoment.arc_rate (h : FirstMoment s ξ μ) (hμ : 2 ≤ μ)
    (ha : 0 < A) (hs : ∀ᶠ N : ℕ in atTop, A*(N:ℝ)^2 ≤ (s N).card)
    (ht : 0 < t) (hk : 0 < K) (hd : 0 < d)
    (h₁ : d < 1-t) (h₂ : d < (2+t)/μ - t) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ u p : ℝ, 0 < p → p ≤ 1 →
      p⁻¹ ≤ K*(N:ℝ)^t → ∀ F : ℝ → ℝ, Between (s N) ξ u p F → ∀ y : ℝ,
        |F y - (s N).card*p|/((s N).card*p) ≤ D*(N:ℝ)^(-d) := by
  obtain ⟨θ,ε,hθ,htθ,hθ1,he,he₁,he₂⟩ := select_rates hμ ht hd h₁ h₂
  obtain ⟨C,hc,hC⟩ := h θ hθ htθ ε he
  refine ⟨4*(K + 7*C/A*(K+K^(1-θ))), by positivity, ?_⟩
  filter_upwards [hC, hs, harmonic_small he, scale_fits (show t < 2 by linarith) K,
      eventually_gt_atTop 0] with N hsum hl hR hfit hn u p hp hp1 hw F hF y
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hL : 0 < ((s N).card:ℝ) := (by positivity : 0 < A*(N:ℝ)^2).trans_le hl
  have hw1 : 1/((N^2:ℕ):ℝ) ≤ p := by
    rw [Nat.cast_pow, one_div, inv_le_comm₀ (by positivity) hp]
    exact hw.trans hfit
  have hbound := discrepancy_between_of_prefix hF y (pow_pos hn 2) hw1 hp1
    (by positivity : 0 ≤ C*(N:ℝ)^ε*N)
    (by positivity : 0 ≤ C*(N:ℝ)^ε*(N:ℝ)^(2-2*θ)) hθ.le hθ1
    (fun m hm => (hsum m (seg.mpr ⟨(seg.mp hm).1, (seg.mp hm).2.trans
      (Nat.pow_le_pow_right hn (by decide : 2 ≤ 6))⟩)).trans_eq (by ring))
  rw [Nat.cast_pow] at hbound
  exact (div_le_div_of_nonneg_right hbound (by positivity : 0 ≤ ((s N).card:ℝ)*p)).trans
    (normalized_first hn' hp hk hc ha hl hR hw hθ1 h₁ he₁ he₂)

/-- A power rate, uniform in the center, admissible scale and endpoint conventions. -/
theorem FirstMoment.uniform_rate (h : FirstMoment s ξ μ) (hμ : 2 ≤ μ)
    (hc : 0 < c) (hs : Growth s c) (ht : 0 < t) (hd : 0 < d)
    (h₁ : d < 1-t) (h₂ : d < (2+t)/μ - t) (hab : a < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ y p : ℝ, (N:ℝ)^(-t) ≤ p → p ≤ cutoff a b →
      ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
        |intervalCount (s N) ξ y p J / ((s N).card*p) - (b-a)| ≤ D*(N:ℝ)^(-d) := by
  have hk := sub_pos.mpr hab
  have ha : 0 < (1-1/2)*c := mul_pos (by norm_num) hc
  have hsize := (hs.eventually_bounds hc (by norm_num : (0:ℝ)<1/2)).mono (fun _ hn => hn.1)
  obtain ⟨D,hD,hD'⟩ := h.arc_rate hμ ha hsize ht (inv_pos.mpr hk) hd h₁ h₂
  refine ⟨(b-a)*D, mul_pos hk hD, ?_⟩
  filter_upwards [hD', hsize, eventually_gt_atTop 0] with N hN hl hn y p hp hq J hJ hJ'
  have hL : 0 < ((s N).card:ℝ) :=
    (mul_pos ha (by positivity : 0 < (N:ℝ)^2)).trans_le hl
  have hp' : 0 < p := (by positivity : 0 < (N:ℝ)^(-t)).trans_le hp
  rw [rescale_error hL hp' hab, mul_assoc (b-a) D]
  exact mul_le_mul_of_nonneg_left
    (hN (a*p) ((b-a)*p) (mul_pos hk hp') (width_upper hp' hq)
      (width_reciprocal (by positivity) hab hp) _ (intervalCount_between _ _ hp' hJ hJ') y) hk.le

/-- B08's all-centers assertion for an abstract list with first frequency moment. -/
theorem FirstMoment.uniform (h : FirstMoment s ξ μ) (hμ : 2 ≤ μ)
    (hc : 0 < c) (hs : Growth s c) (ht : 0 < t) (ht1 : t < 1)
    (htc : t < 2/(μ-1)) : Uniform s ξ t := by
  have hg : 0 < (2+t)/μ - t := by
    rw [sub_pos, lt_div_iff₀ (by linarith)]
    linarith [(lt_div_iff₀ (by linarith : 0 < μ-1)).mp htc]
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (sub_pos.mpr ht1) hg)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd'
  intro a b hab ε he
  obtain ⟨D,_,hD⟩ := h.uniform_rate hμ hc hs ht hd h₁ h₂ hab
  have htend : Tendsto (fun N : ℕ => D*(N:ℝ)^(-d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! ((tendsto_rpow_neg_atTop hd).comp
      tendsto_natCast_atTop_atTop).const_mul D
  filter_upwards [hD, htend.eventually (gt_mem_nhds he)] with N hN hn y p hp hq J hJ hJ'
  exact (hN y p hp hq J hJ hJ').trans_lt hn

theorem Uniform.regular (h : Uniform s ξ t) (y : ℝ) : Regular s ξ t y := by
  intro a b hab J hl hu ε he
  filter_upwards [h a b hab ε he] with N hN p hp hq
  exact hN y p hp hq J hl hu

/-- The literal supremum over scales tends to zero even for centers and
endpoint choices varying with the length of the list. -/
theorem Uniform.tendsto_sup (h : Uniform s ξ t) (ht : 0 < t) (hab : a < b)
    (y : ℕ → ℝ) (J : ℕ → Set ℝ)
    (hl : ∀ N, Set.Ioo a b ⊆ J N) (hu : ∀ N, J N ⊆ Set.Icc a b) :
    Tendsto (fun N : ℕ => sSup ((fun p : ℝ =>
        |intervalCount (s N) ξ (y N) p (J N) / ((s N).card*p) - (b-a)|) ''
      Set.Icc ((N:ℝ)^(-t)) (cutoff a b))) atTop (𝓝 0) := by
  have hc : 0 < cutoff a b := by unfold cutoff; positivity
  have hd := ((tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop).eventually
    (ge_mem_nhds hc)
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hd, h a b hab (ε/2) (half_pos he)] with N hn hh
  let E := (fun p : ℝ =>
      |intervalCount (s N) ξ (y N) p (J N) / ((s N).card*p) - (b-a)|) ''
    Set.Icc ((N:ℝ)^(-t)) (cutoff a b)
  have hne : E.Nonempty := Set.Nonempty.image _ (Set.nonempty_Icc.mpr hn)
  have hb : ε/2 ∈ upperBounds E := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hh (y N) p hp.1 hp.2 (J N) (hl N) (hu N)).le
  have hz : 0 ≤ sSup E := by
    obtain ⟨x,hx⟩ := hne
    have hx' : 0 ≤ x := by obtain ⟨p,_,rfl⟩ := hx; exact abs_nonneg _
    exact hx'.trans (le_csSup ⟨_,hb⟩ hx)
  change dist (sSup E) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hz]
  exact (csSup_le hne hb).trans_lt (half_lt_self he)

end BeyondBox.SelbergArc
