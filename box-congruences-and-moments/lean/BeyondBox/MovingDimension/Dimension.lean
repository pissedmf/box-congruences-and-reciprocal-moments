module

public import BeyondBox.MovingDimension.Cover
public import BeyondBox.MovingDimension.Signed
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Hausdorff dimension of exceptional moving centers
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real BeyondBox.Pairs.Spectrum BeyondBox.SelbergArc
open scoped Classical

namespace BeyondBox.MovingDimension

open scoped Topology ENNReal

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ}
variable {N M i j m : ℕ} {μ t θ ε D d K c C A γ δ p q u v x y a b r : ℝ}

variable {ρ : ℝ≥0∞}

theorem Variance.checked (hv : Variance s ξ μ) (hμ : 2 ≤ μ) (ht : 0 < t)
    (hd : 0 < d) (hd' : d < gain μ t) (hK : 0 < K) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hc : 0 < c) (hcard : Growth s c) (hg : 1 < γ) (hρ : 0 < ρ)
    (hD : 0 ≤ D) (he : t*(1-D) < d) (neg : Bool) :
    ∀ᵐ y ∂content D ρ, y ∈ Set.Ico (0:ℝ) 1 → Grid s ξ y γ δ c neg (ranges K γ t) := by
  obtain ⟨f,hf,hh⟩ := hv.blocks hμ ht hd hd' hK hδ hδ' hc hcard hg hρ hD he neg
  let E := block s ξ γ δ c K t neg
  have hu : ∀ᵐ y ∂content D ρ, ∀ᶠ j in atTop, y ∉ E j j ∪ E j (j+1) := by
    refine eventually_clear (hf.add hf) ?_
    filter_upwards [hh] with j hj
    simp only [ENNReal.ofReal_add hj.1 hj.1]
    exact ⟨add_nonneg hj.1 hj.1,(measure_union_le ..).trans
      (add_le_add (hj.2 j le_rfl) (hj.2 _ (Nat.le_succ j)))⟩
  filter_upwards [hu] with y hy hu
  filter_upwards [hy] with j hj i hi
  have hh (m : ℕ) (hn : ¬Good s ξ y δ c neg (size γ m) (width γ i)) : y ∈ E j m :=
    Set.mem_iUnion₂.mpr ⟨i,hi,not_not.mp hn,hu⟩
  exact ⟨by_contra fun hn => hj (.inl (hh j hn)),by_contra fun hn => hj (.inr (hh _ hn))⟩

theorem Variance.side_control (hv : Variance s ξ μ) (hμ : 2 ≤ μ) (ht : 0 < t)
    (hd : 0 < d) (hd' : d < gain μ t) (hK : 0 < K)
    (hs : Monotone s) (hc : 0 < c) (hcard : Growth s c) (hρ : 0 < ρ)
    (hD : 0 ≤ D) (he : t*(1-D) < d) :
    ∀ᵐ y ∂content D ρ, y ∈ Set.Ico (0:ℝ) 1 → SideControl s ξ y (window K t) := by
  have ht' : t < 2 := by linarith [gain_le hμ ht]
  have htolerance (k : ℕ) : tolerance k ≤ 1 := by
    have hk := base_le k
    unfold base at hk
    linarith
  have ha := ae_all_iff.mpr fun k : ℕ => ae_all_iff.mpr fun neg =>
    hv.checked hμ ht hd hd' hK (tolerance_pos k) (htolerance k) hc hcard (base_gt k) hρ hD he neg
  filter_upwards [ha] with y hy hu
  exact of_grids hs hc hcard fun k neg =>
    ⟨_,ranges_fit hK (base_gt k) (base_le k) ht ht',hy k neg hu⟩

theorem Variance.all (hv : Variance s ξ μ) (hμ : 2 ≤ μ) (ht : 0 < t)
    (hd : 0 < d) (hd' : d < gain μ t)
    (hs : Monotone s) (hc : 0 < c) (hcard : Growth s c)
    (hD : 0 ≤ D) (he : t*(1-D) < d) :
    ∀ᵐ y ∂critical D, y ∈ Set.Ico (0:ℝ) 1 → AllWidths s ξ y t := by
  rw [ae_iff]
  refine critical_null fun ρ hρ => ae_iff.mp (all_widths fun _ hK => ?_)
  exact hv.side_control hμ ht hd hd' hK hs hc hcard hρ hD he

variable {J : Set ℝ}

def errors (s : ℕ → Finset ι) (ξ : ι → ℝ) (t y a b : ℝ) (J : Set ℝ) (N : ℕ) :=
  (fun p : ℝ => |intervalCount (s N) ξ y p J/((s N).card*p) - (b-a)|) ''
    Set.Icc ((N:ℝ)^(-t)) (cutoff a b)

def supError (s : ℕ → Finset ι) (ξ : ι → ℝ) (t y a b : ℝ) (J : Set ℝ) (N : ℕ) :=
  sSup (errors s ξ t y a b J N)

theorem Regular.tendsto_sup (h : Regular s ξ t y) (ht : 0 < t) (hab : a < b)
    (hl : Set.Ioo a b ⊆ J) (hu : J ⊆ Set.Icc a b) :
    Tendsto (supError s ξ t y a b J) atTop (𝓝 0) := by
  have h₀ : 0 < cutoff a b := by unfold cutoff; positivity
  have hd := ((tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop).eventually
    (ge_mem_nhds h₀)
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hd,h a b hab J hl hu (ε/2) (half_pos he)] with N hn hh
  have hne : (errors s ξ t y a b J N).Nonempty :=
    Set.Nonempty.image _ (Set.nonempty_Icc.mpr hn)
  have hb : ε/2 ∈ upperBounds (errors s ξ t y a b J N) := by
    rintro x ⟨p,hp,rfl⟩
    exact (hh p hp.1 hp.2).le
  have hpos : 0 ≤ supError s ξ t y a b J N := by
    obtain ⟨x,hx⟩ := hne
    have hxx : 0 ≤ x := by obtain ⟨p,_,rfl⟩ := hx; exact abs_nonneg _
    exact hxx.trans (le_csSup ⟨_,hb⟩ hx)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hpos]
  exact (csSup_le hne (fun _ hx => hb hx)).trans_lt (half_lt_self he)

def failedSup (s : ℕ → Finset ι) (ξ : ι → ℝ) (t : ℝ) :=
  {y ∈ Set.Ico (0:ℝ) 1 | ∃ a b : ℝ, a < b ∧ ∃ J : Set ℝ,
    Set.Ioo a b ⊆ J ∧ J ⊆ Set.Icc a b ∧ ¬Tendsto (supError s ξ t y a b J) atTop (𝓝 0)}

theorem failedSup_subset (ht : 0 < t) :
    failedSup s ξ t ⊆ exceptional s ξ t := by
  rintro y ⟨hy,a,b,hab,J,hl,hu,hn⟩
  exact ⟨hy,fun h => hn (h.tendsto_sup ht hab hl hu)⟩

/-- For each dimension strictly above the predicted threshold, the exceptional
set has zero Hausdorff measure in that dimension. -/
theorem hausdorff_null (hμ : 2 ≤ μ) (ht : 0 < t) (ht' : t < 2/(μ-1))
    (hs : Monotone s) (hc : 0 < c) (hcard : Growth s c) (hv : Variance s ξ μ)
    (hD : max 0 (1 - gain μ t/t) < D) :
    μH[D] (exceptional s ξ t) = 0 := by
  obtain ⟨E,hE,hE'⟩ := exists_between hD
  obtain ⟨hE₀,hE₁⟩ := max_lt_iff.mp hE
  have hg := gain_pos hμ ht'
  have he : t*(1-E) < gain μ t := by
    rw [mul_comm,← lt_div_iff₀ ht]
    linarith
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hg he)
  obtain ⟨hd₀,hd₁⟩ := max_lt_iff.mp hd
  have hb := hv.all hμ ht hd₀ hd' hs hc hcard hE₀.le hd₁
  refine (Measure.absolutelyContinuous_of_le (comparison hE₀ hE')) ?_
  refine measure_mono_null ?_ (ae_iff.mp hb)
  exact fun _ hx hy => hx.2 (hy hx.1).regular

/-- B08, exceptional-center dimension for a fixed exponent. -/
theorem upper_dimension (hμ : 2 ≤ μ) (ht : 0 < t) (ht' : t < 2/(μ-1))
    (hs : Monotone s) (hc : 0 < c)
    (hcard : Tendsto (fun N : ℕ => ((s N).card:ℝ)/(N:ℝ)^2) atTop (𝓝 c))
    (hv : Variance s ξ μ) :
    dimH (exceptional s ξ t) ≤ ENNReal.ofReal (max 0 (1 - (2*(2+t)/μ-2*t)/t)) := by
  exact BeyondBox.Pairs.Correlation.Cantor.dim_upper fun _ hD =>
    hausdorff_null hμ ht ht' hs hc hcard hv hD

theorem upper_dimension_sup (hμ : 2 ≤ μ) (ht : 0 < t) (ht' : t < 2/(μ-1))
    (hs : Monotone s) (hc : 0 < c) (hcard : Growth s c) (hv : Variance s ξ μ) :
    dimH (failedSup s ξ t) ≤ ENNReal.ofReal (max 0 (1 - gain μ t/t)) :=
  (dimH_mono (failedSup_subset ht)).trans (upper_dimension hμ ht ht' hs hc hcard hv)

def failedCircle (s : ℕ → Finset ι) (ξ : ι → ℝ) (t : ℝ) : Set (AddCircle (1:ℝ)) :=
  (fun x : ℝ => (x : AddCircle (1:ℝ))) '' failedSup s ξ t

theorem quotient_dim (E : Set ℝ) :
    dimH ((fun x : ℝ => (x : AddCircle (1:ℝ))) '' E) ≤ dimH E := by
  have hp : LipschitzWith 1 (fun x : ℝ => (x : AddCircle (1:ℝ))) := by
    refine LipschitzWith.mk_one fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm (S:=AddSubgroup.zmultiples (1:ℝ)) (m:=x-y)
  exact hp.dimH_image_le E

/-- The same assertion in the quotient metric on the unit circle. -/
theorem upper_dimension_circle (hμ : 2 ≤ μ) (ht : 0 < t) (ht' : t < 2/(μ-1))
    (hs : Monotone s) (hc : 0 < c) (hcard : Growth s c) (hv : Variance s ξ μ) :
    dimH (failedCircle s ξ t) ≤ ENNReal.ofReal (max 0 (1 - gain μ t/t)) :=
  (quotient_dim _).trans (upper_dimension_sup hμ ht ht' hs hc hcard hv)

theorem eleven_tenths (hs : Monotone s) (hc : 0 < c) (hcard : Growth s c)
    (hv : Variance s ξ 2) : dimH (exceptional s ξ (11/10)) ≤ 2/11 := by
  have h := upper_dimension (le_refl 2) (by norm_num : (0:ℝ) < 11/10)
    (by norm_num) hs hc hcard hv
  norm_num [ENNReal.ofReal_div_of_pos] at h
  exact h

end BeyondBox.MovingDimension
