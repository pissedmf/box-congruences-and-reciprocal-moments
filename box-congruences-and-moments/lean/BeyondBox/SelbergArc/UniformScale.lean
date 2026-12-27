module

public import BeyondBox.MovingDimension.Powers
public import BeyondBox.Gauge.Radius
public import BeyondBox.SelbergArc.Main

/-!
# Scaled arcs and exponent choices for uniform moving-center discrepancy
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SelbergArc

open Filter Real Pairs.Size Pairs.Variance
open MovingDimension MeasureTheory
open Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler
open scoped Topology

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ}

/-- First absolute frequency moment on finite prefixes of the frequency range. -/
def FirstMoment (s : ℕ → Finset ι) (ξ : ι → ℝ) (μ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/μ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m ∈ segmentN (N^6),
      ∑ h ∈ segmentN m, ‖∑ i ∈ s N, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖ ≤
        C*(N:ℝ)^ε*((N:ℝ)*m + (N:ℝ)^(2-2*θ)*(m:ℝ)^(1-θ))

/-- The threshold for `N` is independent of the center, scale and endpoint choices. -/
def Uniform (s : ℕ → Finset ι) (ξ : ι → ℝ) (t : ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ y p : ℝ, (N:ℝ)^(-t) ≤ p → p ≤ cutoff a b →
      ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
        |intervalCount (s N) ξ y p J / ((s N).card*p) - (b-a)| < ε

variable {μ t d θ ε n p A C K : ℝ}

theorem select_rates (hμ : 2 ≤ μ) (ht : 0 < t)
    (hd : 0 < d) (h₁ : d < 1-t) (h₂ : d < (2+t)/μ - t) :
    ∃ θ ε : ℝ, 0 < θ ∧ θ < 1/μ ∧ θ ≤ 1 ∧ 0 < ε ∧
      2*ε-1+t ≤ -d ∧ 2*ε-2*θ+t*(1-θ) ≤ -d := by
  have h : (d+t)/(2+t) < 1/μ := by
    rw [div_lt_iff₀ (by positivity), one_div, inv_mul_eq_div]
    exact lt_sub_iff_add_lt.mp h₂
  obtain ⟨θ,hθ,hθ'⟩ := exists_between h
  have htθ := (div_lt_iff₀ (by positivity : 0 < 2+t)).mp hθ
  obtain ⟨ε,he,he'⟩ := exists_between (lt_min
    (by linarith : (0:ℝ) < (1-t-d)/2) (by linarith : (0:ℝ) < (2*θ-t*(1-θ)-d)/2))
  obtain ⟨hx,hy⟩ := lt_min_iff.mp he'
  exact ⟨θ, ε, lt_trans (by positivity) hθ, hθ', hθ'.le.trans
    ((div_le_one (by linarith)).mpr (by linarith)), he, by linarith, by linarith⟩

theorem harmonic_small (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 + H (N^2) ≤ 7*(N:ℝ)^ε := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 he).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2]
    with N hN h₂
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from h₂)
  change ‖(log (N:ℝ))^(1:ℝ)‖ ≤ ‖(N:ℝ)^ε‖ at hN
  rw [rpow_one, norm_of_nonneg (log_nonneg hn.le), norm_of_nonneg (by positivity)] at hN
  linarith [(Pairs.Spectrum.harmonic_log h₂).1, one_le_rpow hn.le he.le]

private theorem normalize (hn : 0 < n) (hp : 0 < p) (hA : 0 < A) (C θ ε : ℝ) :
    7*n^ε*(C*n^ε*n + C*n^ε*n^(2-2*θ)*p^θ)/(A*n^2*p) =
      7*C/A*(n^(2*ε-1)*p⁻¹ + n^(2*ε-2*θ)*(p⁻¹)^(1-θ)) := by
  rw [rpow_sub hn, rpow_sub hn, rpow_sub hn, inv_rpow hp.le, rpow_sub hp,
    rpow_two, rpow_one, rpow_one, show n^(2*ε) = n^ε * n^ε by rw [two_mul, rpow_add hn]]
  field_simp

theorem scaled_power_bound (hn : 1 ≤ n) (hp : 0 < p) (hk : 0 < K)
    (hw : p⁻¹ ≤ K*n^t) (hθ : θ ≤ 1)
    (he : 2*ε-1+t ≤ -d) (he' : 2*ε-2*θ+t*(1-θ) ≤ -d) :
    n^(2*ε-1)*p⁻¹ + n^(2*ε-2*θ)*(p⁻¹)^(1-θ) ≤
      (K+K^(1-θ))*n^(-d) := by
  have hn' := zero_lt_one.trans_le hn
  have hf : 0 ≤ 1-θ := by linarith
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ n^(2*ε-1)*(K*n^t) := by gcongr
      _ = K*n^(2*ε-1+t) := by rw [rpow_add hn']; ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ n^(2*ε-2*θ)*(K*n^t)^(1-θ) := by gcongr
    _ = K^(1-θ)*n^(2*ε-2*θ+t*(1-θ)) := by
      rw [mul_rpow hk.le (by positivity), rpow_add hn', rpow_mul hn'.le t]
      ring
    _ ≤ _ := by gcongr

/-- Normalize the endpoint contribution and both modes of the first moment. -/
theorem normalized_first {L R : ℝ} (hn : 1 ≤ n) (hp : 0 < p) (hk : 0 < K)
    (hc : 0 < C) (ha : 0 < A) (hl : A*n^2 ≤ L) (hR : R ≤ 7*n^ε)
    (hw : p⁻¹ ≤ K*n^t) (hθ : θ ≤ 1) (ht : d < 1-t)
    (he : 2*ε-1+t ≤ -d) (he' : 2*ε-2*θ+t*(1-θ) ≤ -d) :
    4*(L/n^2 + R*(C*n^ε*n + C*n^ε*n^(2-2*θ)*p^θ))/(L*p) ≤
      (4*(K + 7*C/A*(K+K^(1-θ))))*n^(-d) := by
  have hn' := zero_lt_one.trans_le hn
  have hL : 0 < L := (by positivity : 0 < A*n^2).trans_le hl
  rw [mul_div_assoc, add_div, mul_assoc 4 _ (n^(-d)), add_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · calc
      _ = n^(-(2:ℝ))*p⁻¹ := by rw [rpow_neg hn'.le, rpow_two]; field_simp
      _ ≤ n^(-(2:ℝ))*(K*n^t) := by gcongr
      _ = K*n^(-2+t) := by rw [rpow_add hn']; ring
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ 7*n^ε*(C*n^ε*n + C*n^ε*n^(2-2*θ)*p^θ)/(A*n^2*p) := by gcongr
    _ = 7*C/A*(n^(2*ε-1)*p⁻¹ + n^(2*ε-2*θ)*(p⁻¹)^(1-θ)) := normalize hn' hp ha C θ ε
    _ ≤ _ := by
      rw [mul_assoc (7*C/A) (K + _)]
      exact mul_le_mul_of_nonneg_left (scaled_power_bound hn hp hk hw hθ he he') (by positivity)

variable {a b : ℝ} {J : Set ℝ}

theorem intervalCount_between (s : Finset ι) (ξ : ι → ℝ)
    (hp : 0 < p) (hl : Set.Ioo a b ⊆ J) (hu : J ⊆ Set.Icc a b) :
    Between s ξ (a*p) ((b-a)*p) (fun y => intervalCount s ξ y p J) := by
  intro y
  simp only [periodicIntervalIndicator_eq, intervalCount, sum_boole,
    show a*p + (b-a)*p = b*p by ring]
  constructor
  · apply Nat.cast_le.mpr
    refine card_le_card fun i hi => ?_
    obtain ⟨hi,z,hz⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,z,(ξ i-y-z)/p,hl ?_,(div_mul_cancel₀ _ hp.ne').symm⟩
    rw [Set.mem_Ioo, lt_div_iff₀ hp, div_lt_iff₀ hp]
    exact hz
  apply Nat.cast_le.mpr
  refine card_le_card fun i hi => ?_
  obtain ⟨hi,z,w,hw,hz⟩ := mem_filter.mp hi
  obtain ⟨ha,hb⟩ := hu hw
  refine mem_filter.mpr ⟨hi,z,?_⟩
  rw [hz, Set.mem_Icc]
  exact ⟨mul_le_mul_of_nonneg_right ha hp.le, mul_le_mul_of_nonneg_right hb hp.le⟩

theorem measurable_interval (hl : Set.Ioo a b ⊆ J) (hu : J ⊆ Set.Icc a b) :
    MeasurableSet J := by
  have hs : J \ Set.Ioo a b ⊆ ({a,b} : Set ℝ) := by
    rintro x ⟨hx,hn⟩
    obtain ⟨ha,hb⟩ := hu hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h : x = a
    · exact Or.inl h
    exact Or.inr (le_antisymm hb (le_of_not_gt (fun hx' => hn ⟨lt_of_le_of_ne ha (fun h' => h h'.symm),hx'⟩)))
  have he : J = Set.Ioo a b ∪ (J \ Set.Ioo a b) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ Set.Ioo a b
      · exact Or.inl h
      exact Or.inr ⟨hx,h⟩
    rintro (hx|hx)
    · exact hl hx
    exact hx.1
  rw [he]
  exact measurableSet_Ioo.union (((Set.finite_singleton b).insert a).subset hs).measurableSet

theorem good_intervalCount (s : Finset ι) (ξ : ι → ℝ)
    (hp : 0 < p) (hl : Set.Ioo a b ⊆ J) (hu : J ⊆ Set.Icc a b) :
    Good (fun y => intervalCount s ξ y p J) := by
  have he (x : ℝ) : (∃ w ∈ J, x = w*p) ↔ x/p ∈ J := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      rwa [mul_div_cancel_right₀ _ hp.ne']
    exact fun h => ⟨x/p,h,(div_mul_cancel₀ _ hp.ne').symm⟩
  simp only [intervalCount, he]
  refine good_sum (F := fun i y => if ∃ z : ℤ, (ξ i-y-z)/p ∈ J then 1 else 0) (fun i _ => ?_)
  refine ⟨Measurable.ite ?_ measurable_const measurable_const,1,fun y => ?_⟩
  · rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun z => (measurable_interval hl hu).preimage
      (((measurable_const.sub measurable_id).sub_const (z:ℝ)).div_const p)
  dsimp only
  split <;> simp

theorem width_upper (hp : 0 < p) (hq : p ≤ cutoff a b) : (b-a)*p ≤ 1 := by
  have hm : 0 ≤ max |a| |b| := (abs_nonneg _).trans (le_max_left ..)
  have hb : b-a ≤ 4+4*max |a| |b| := by
    linarith [le_abs_self b, neg_le_abs a, le_max_left |a| |b|, le_max_right |a| |b|]
  rw [cutoff, le_div_iff₀ (by positivity), mul_comm p] at hq
  exact (mul_le_mul_of_nonneg_right hb hp.le).trans hq

theorem width_reciprocal (hn : 0 < n) (hab : a < b) (hl : n^(-t) ≤ p) :
    ((b-a)*p)⁻¹ ≤ (b-a)⁻¹ * n^t := by
  have hp : 0 < p := (by positivity : 0 < n^(-t)).trans_le hl
  have hd := sub_pos.mpr hab
  rw [Real.rpow_neg hn.le] at hl
  rw [mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ (by positivity) hp).mp hl) (by positivity)

theorem rescale_error {z L : ℝ} (hL : 0 < L) (hp : 0 < p) (hab : a < b) :
    |z/(L*p) - (b-a)| = (b-a) * (|z-L*((b-a)*p)|/(L*((b-a)*p))) := by
  have hd : 0 < b-a := sub_pos.mpr hab
  have h : z/(L*p) - (b-a) = (z-L*((b-a)*p))/(L*p) := by field_simp
  rw [h, abs_div, abs_of_pos (mul_pos hL hp)]
  field_simp

end BeyondBox.SelbergArc
