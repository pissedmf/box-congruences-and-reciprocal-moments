module

public import BeyondBox.MultiplierMoment.Family

/-!
# Ordered sample points and disjoint intervals on a finer grid
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open Real

variable {W U X : ℕ} {I : Finset ℤ} {s : Finset ℕ} {A : ℕ → Finset ℤ}
    {θ : ℤ → ℝ} {δ : ℝ}

theorem Interval.between (h : Interval I) {i j k : ℤ} (hi : i ∈ I) (hk : k ∈ I)
    (h1 : i ≤ j) (h2 : j ≤ k) : j ∈ I := by
  obtain ⟨x, y, _, rfl⟩ := h
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1.trans_le h1, h2.trans (mem_Ioc.mp hk).2⟩

theorem interval_of_between (h : ∀ i ∈ I, ∀ k ∈ I, ∀ j : ℤ, i ≤ j → j ≤ k → j ∈ I) :
    Interval I := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact ⟨0, 0, le_rfl, by simp⟩
  refine ⟨I.min' hI - 1, I.max' hI, by have := min'_le_max' I hI; omega, ?_⟩
  ext j
  rw [mem_Ioc]
  exact ⟨fun hj => ⟨by have := min'_le I j hj; omega, le_max' I j hj⟩,
    fun hj => h _ (min'_mem I hI) _ (max'_mem I hI) j (by omega) hj.2⟩

/-- The points are strictly ordered with a uniform separation and stay
away from the endpoints of a period. -/
structure Nodes (W : ℕ) (θ : ℤ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  range : ∀ i ∈ initial W, δ ≤ θ i ∧ θ i ≤ 1 - δ
  gap : ∀ i ∈ initial W, ∀ k ∈ initial W, i < k → θ i + δ ≤ θ k - δ

def point (U : ℕ) (z : ℤ) := ((z.toNat - 1 : ℕ) : ℝ) / U

def pixel (U : ℕ) (θ : ℤ → ℝ) (δ : ℝ) (I : Finset ℤ) :=
  (initial U).filter fun z => ∃ i ∈ I, ∃ k ∈ I, θ i - δ ≤ point U z ∧ point U z < θ k + δ

theorem point_mono {z w : ℤ} (h : z ≤ w) : point U z ≤ point U w :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

theorem pixel_interval (U : ℕ) (θ : ℤ → ℝ) (δ : ℝ) (I : Finset ℤ) :
    Interval (pixel U θ δ I) := by
  refine interval_of_between fun x hx y hy z hxz hzy => ?_
  obtain ⟨hx, i, hi, _, _, hu, _⟩ := mem_filter.mp hx
  obtain ⟨hy, _, _, k, hk, _, hv⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(interval_initial _).between hx hy hxz hzy, i, hi, k, hk,
    hu.trans (point_mono hxz), (point_mono hzy).trans_lt hv⟩

theorem Family.pixel (ha : Family W s A) (hn : Nodes W θ δ) (U : ℕ) :
    Family U s (fun i => MultiplierMoment.pixel U θ δ (A i)) := by
  refine ⟨fun _ _ => pixel_interval _ _ _ _, fun _ _ => filter_subset _ _, ?_⟩
  intro i hi j hj z h1 h2
  obtain ⟨_, a, ha', b, hb, h1, h2'⟩ := mem_filter.mp h1
  obtain ⟨_, c, hc, d, hd, h3, h4⟩ := mem_filter.mp h2
  have h5 : a ≤ d := le_of_not_gt fun h =>
    (not_le.mpr (h1.trans_lt h4)) (hn.gap _ (ha.inside j hj hd) _ (ha.inside i hi ha') h)
  have h6 : c ≤ b := le_of_not_gt fun h =>
    (not_le.mpr (h3.trans_lt h2')) (hn.gap _ (ha.inside i hi hb) _ (ha.inside j hj hc) h)
  rcases le_total a c with h | h
  · exact ha.separate i hi j hj _ ((ha.valid i hi).between ha' hb h h6) hc
  exact ha.separate i hi j hj _ ha' ((ha.valid j hj).between hc hd h h5)

theorem pixel_mem (hn : Nodes W θ δ) (hi : Interval I) (hs : I ⊆ initial W)
    {z n : ℤ} (hz : z ∈ initial U) (hn' : n ∈ initial W) (h : |point U z - θ n| < δ) :
    z ∈ pixel U θ δ I ↔ n ∈ I := by
  rw [abs_lt] at h
  refine ⟨fun hh => ?_, fun hh => mem_filter.mpr ⟨hz, n, hh, n, hh, by linarith, by linarith⟩⟩
  obtain ⟨_, i, hi', k, hk, h1, h2⟩ := mem_filter.mp hh
  refine hi.between hi' hk ?_ ?_
  · exact le_of_not_gt fun hh => by linarith [hn.gap _ hn' _ (hs hi') hh]
  exact le_of_not_gt fun hh => by linarith [hn.gap _ (hs hk) _ hn' hh]

def angle (X : ℕ) (n : ℤ) := 1 / 4 + log n / (8 * (X : ℝ))

def spacing (X : ℕ) := 1 / (16 * (X : ℝ)^2)

theorem log_nodes (hx : 0 < X) (hw : W ≤ X) : Nodes W (angle X) (spacing X) := by
  have hp : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have h1 (i) (hi : i ∈ initial W) : 1 ≤ (i : ℝ) ∧ (i : ℝ) ≤ X := by
    obtain ⟨h, h'⟩ := mem_initial.mp hi
    exact_mod_cast (show 1 ≤ i ∧ i ≤ (X : ℤ) by omega)
  constructor
  · unfold spacing; positivity
  · intro i hi
    obtain ⟨h, h'⟩ := h1 i hi
    have he : spacing X ≤ 1 / 4 := by
      unfold spacing
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    have h2 : 0 ≤ log i / (8 * (X : ℝ)) := div_nonneg (log_nonneg h) (by positivity)
    have h3 : log i / (8 * (X : ℝ)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le h)]
    unfold angle
    constructor <;> linarith
  intro i hi k hk hik
  obtain ⟨hi', _⟩ := h1 i hi
  obtain ⟨hk', hk''⟩ := h1 k hk
  have h2 : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k from hik)
  have h3 := log_le_sub_one_of_pos (by positivity : 0 < (i : ℝ) / k)
  rw [log_div (by positivity) (by positivity)] at h3
  have h4 : 1 / (X : ℝ) ≤ 1 - (i : ℝ) / k := by
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity) hk'').trans ?_
    rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
    linarith
  have h5 := div_le_div_of_nonneg_right (show 1 / (X : ℝ) ≤ log k - log i by linarith)
    (show 0 ≤ 8 * (X : ℝ) by positivity)
  rw [sub_div] at h5
  unfold angle spacing
  linarith [show 1 / (X : ℝ) / (8 * X) = 2 * (1 / (16 * (X : ℝ)^2)) by field_simp; norm_num]

end BeyondBox.MultiplierMoment
