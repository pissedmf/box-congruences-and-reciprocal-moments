module

public import BeyondBox.DivisorProfile.Density

/-!
# The normalized Erdős–Hooley function
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

def logCount (m : ℕ) (u : ℝ) := #{d ∈ m.divisors | u < Real.log (d:ℕ) ∧ Real.log (d:ℕ) ≤ u+1}

def delta (m : ℕ) : ℝ := ⨆ u : ℝ, (logCount m u : ℝ)

theorem logCount_le (m : ℕ) (u : ℝ) : (logCount m u : ℝ) ≤ delta m := by
  refine le_ciSup (f := fun v => (logCount m v : ℝ)) ?_ u
  refine ⟨(m.divisors.card : ℝ), ?_⟩
  rintro _ ⟨y,rfl⟩
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem delta_pos {m : ℕ} (hm : 0 < m) : 0 < delta m := by
  refine lt_of_lt_of_le ?_ (logCount_le m (-1))
  rw [Nat.cast_pos, logCount, card_pos]
  exact ⟨1, mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.ne', by norm_num⟩⟩

theorem reparam_count (r n : ℕ) {X : ℝ} (hX : 1 < X) (x : ℝ) :
    countDiv r X n (Set.Ioc x (x+scale 1 X)) =
      logCount (n^r) (x * Real.log X + (r:ℝ)/2 * Real.log n) := by
  have hd (s : Set ℝ) (d : ℕ) :
      d ∈ (n^r).divisors.filter (fun y => divPos r X n y ∈ s) ↔
      d ∈ (n^r).divisors ∧ divPos r X n d ∈ s := mem_filter
  unfold countDiv logCount
  apply congrArg Finset.card
  ext d
  have hL := Real.log_pos hX
  rw [hd, mem_filter, Set.mem_Ioc, divPos, scale_one hX, lt_div_iff₀ hL,
    div_le_iff₀ hL, add_mul, inv_mul_cancel₀ hL.ne']
  exact and_congr_right fun _ => and_congr (by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)

theorem WindowApprox.delta_estimate {n r : ℕ} {X ε : ℝ} {f : ℝ → ℝ}
    (h : WindowApprox r X n (scale 1 X) ε f) (hX : 1 < X) (hn : 0 < n)
    (hb : BddAbove (Set.range f)) :
    |Real.log X * delta (n^r) / (n^r).divisors.card - peak f| ≤ ε := by
  have ht : (0:ℝ) < (n^r).divisors.card := Nat.cast_pos.mpr (tau_pos r hn)
  have hL := Real.log_pos hX
  have hx (x : ℝ) := h x _ measurableSet_Ioc Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self
  have eqw (u : ℝ) : u / (n^r).divisors.card / scale 1 X =
      Real.log X * u / (n^r).divisors.card := by
    rw [scale_one hX, div_inv_eq_mul]
    ring
  simp_rw [reparam_count r n hX, eqw] at hx
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le', ← le_sub_iff_add_le]
    apply ciSup_le
    intro x
    have h₁ := (abs_le.mp (hx x)).1
    have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (logCount_le (n^r) (x * Real.log X + (r:ℝ)/2 * Real.log n)) hL.le) ht.le
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ ht, mul_comm (Real.log X), ← le_div_iff₀ hL]
    apply ciSup_le
    intro u
    let x := (u - (r:ℝ)/2 * Real.log n) / Real.log X
    have h₁ := (abs_le.mp (hx x)).2
    have heq : x * Real.log X + (r:ℝ)/2 * Real.log n = u := by
      unfold x
      rw [div_mul_cancel₀ _ hL.ne', sub_add_cancel]
    rw [heq] at h₁
    rw [le_div_iff₀ hL, mul_comm _ (Real.log X), ← div_le_iff₀ ht]
    have h₂ : f x ≤ peak f := le_ciSup hb x
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ} {r : ℕ} {G : Ω → ℝ → ℂ} {b : ℝ}

theorem delta_in_probability (hu : UniformInteger μ n) (hb : 1 < b)
    (ht : BandTail μ n r b) (ha : LowAgreement μ n r G)
    (hG : ∀ ω, Continuous (G ω)) (hG' : ∀ ω t, ‖G ω t‖ ≤ 1) :
    InProb μ (fun X ω => Real.log X * delta ((n X ω)^r) / ((n X ω)^r).divisors.card)
      (fun ω => peak (profile (G ω))) := by
  have hl := localLaw_of_bands hu (le_refl (0:ℝ)) (by simpa using hb) ht ha hG hG'
  have hs := summable_ae (by linarith : 0 < b) ht ha hG
  intro ε hε η hη
  filter_upwards [hu, hl ε hε η hη, eventually_gt_atTop (1:ℝ)] with X huX hlX hX
  rw [add_zero] at hlX
  refine (hlX.and_ae (huX.2.1.and hs)).mono ?_
  rintro ω ⟨hw,hn,hω⟩
  exact hw.delta_estimate hX (mem_Icc.mp hn).1 (profile_bdd (hG ω) (hG' ω) hω)

theorem delta_distribution (hu : UniformInteger μ n) (hb : 1 < b)
    (ht : BandTail μ n r b) (ha : LowAgreement μ n r G)
    (hG : ∀ ω, Continuous (G ω)) (hG' : ∀ ω t, ‖G ω t‖ ≤ 1) :
    LawLimit μ (fun X ω => Real.log X * delta ((n X ω)^r) / ((n X ω)^r).divisors.card)
      (fun x => μ.real {ω | peak (profile (G ω)) ≤ x}) :=
  (delta_in_probability hu hb ht ha hG hG').lawLimit

end BeyondBox.DivisorProfile
