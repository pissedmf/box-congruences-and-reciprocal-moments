module

public import BeyondBox.LocalAssembly.Rectangles

/-!
# Supplying the simultaneous scale for the column and failure laws
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples BeyondBox.TupleBudgets Real Filter
open BeyondBox.MarkedThreshold

variable {ι : Type*} [Fintype ι] {Q X q : ℕ} {I J : ι → Segment} {M α : ι → ℝ}
  {D L η ρ R : ℝ} {s : ℤ}

def cap (J : ι → Segment) : ℕ := ∑ i, upper J i

def exposed (α : ι → ℝ) (L η : ℝ) (i : ι) := L^(α i-2*η)

namespace Setup

variable (z : Setup Q X I M α s D L ρ η)
include z

theorem threshold (i : ι) :
    L^η ≤ exposed α L η i ∧ exposed α L η i ≤ L ∧ L^(ρ+η) ≤ exposed α L η i := by
  exact ⟨rpow_le_rpow_of_exponent_le z.one (by linarith [z.gaps i,z.pos,z.rho]),
    (rpow_le_rpow_of_exponent_le z.one
      (show α i-2*η ≤ 1 by linarith [z.bound i,z.pos])).trans_eq (rpow_one L),
    rpow_le_rpow_of_exponent_le z.one (by linarith [z.gaps i,z.pos])⟩

theorem log_height (i : ι) : log 2 + log (M i) - |D| * log L ≤ log (heights I i) := by
  have h := z.h.long i
  rw [z.hl] at h
  have hl := z.positive
  have hm := z.h.positive i
  have hh := log_le_log (show 0 < 2 * (M i * L^(-D)) by positivity)
    (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [log_mul (by norm_num) (by positivity), log_mul hm.ne' (by positivity), log_rpow hl] at hh
  unfold heights
  linarith [mul_le_mul_of_nonneg_right (le_abs_self D) (log_nonneg z.one)]

theorem interval (h : Bounded I J) (i : ι) :
    IntervalScale L |D| η (log (M i)) (exposed α L η i) (heights I i)
      (lower J i) (upper J i) (LocalAssembly.cap J) := by
  obtain ⟨⟨hp,hl⟩,hu⟩ := z.integers h i
  have h₁ := (z.threshold i).1
  have h₂ := (z.threshold i).2.1
  have ho : lower J i ≤ upper J i := (J i).start_le_stop
  refine ⟨(one_le_rpow z.one z.pos.le).trans h₁, h₂, ?_, hp, hl, ho,
    single_le_sum (f := upper J) (fun _ _ => Nat.zero_le _) (mem_univ i),
    z.realHeight i, by linarith [z.log_height i,log_two_pos], ?_⟩
  · have hg := z.h.growth i
    rw [z.hl] at hg
    rw [exposed, ← Real.rpow_add z.positive]
    exact (rpow_le_rpow_of_exponent_le z.one (by linarith [z.pos] : α i-2*η+η ≤ α i)).trans hg
  · have hx := log_le_log (Nat.cast_pos.mpr (hp.trans_le ho)) hu
    rw [log_mul (by norm_num) (z.h.positive i).ne'] at hx
    linarith [z.log_height i]

theorem origin (h : Bounded I J) (hq : q ∈ Ico Q (2*Q)) (hc : q.Coprime s.natAbs)
    (g : WeightScale s (Fintype.card ι) L R η) :
    Origin (fun i => log (M i)) (exposed α L η) (heights I) (visible L R ρ)
      (lower J) (upper J) (LocalAssembly.cap J) q X s L |D| R η :=
  ⟨z.interval h, z.major h, fun i => visible_subset g z.rho z.pos (z.threshold i).2.2,
    subset_union_left, fun i => (z.threshold i).1,
    z.h.modulus.trans_le (mem_Ico.mp hq).1, hc, z.e.logUpper, z.product_upper hq h⟩

theorem primary_range (g : WeightScale s (Fintype.card ι) L R η) (i : ι)
    (j : ℕ) (hj : j ∈ indexedUnion (primary (layout X L ρ η α) i)) :
    band j ⊆ logPrimes (exposed α L η i) \ visible L R ρ ∧
    L^η ≤ (2:ℝ)^j ∧ (2:ℝ)^(j+1) ≤ L := by
  obtain ⟨hl,hu⟩ := primary_ranges i j hj
  exact ⟨band_subset (visible_subset g z.rho z.pos le_rfl) hl hu,
    (rpow_le_rpow_of_exponent_le z.one (show η ≤ ρ + η by linarith [z.rho])).trans hl,
    hu.trans (z.threshold i).2.1⟩

end Setup

variable [Nonempty ι]

def Estimable (P : ProductInput) (Q : ℕ) (I : ι → Segment) (α : ι → ℝ)
    (s : ℤ) (L R ρ η : ℝ) : Prop :=
  ∀ q ∈ Ico Q (2*Q), q.Coprime s.natAbs → ∀ J, Bounded I J →
    ∃ d : ModelData (fun i => logPrimes (exposed α L η i)) (visible L R ρ)
      (lower J) (upper J) (weightCut L R) (cap J) q (TupleBudgets.depth L) s,
      Estimates P d (heights I) L R η

theorem estimable_eventually (P : ProductInput) (li : HumphriesInput)
    (α : ι → ℝ) (D ρ : ℝ) (hs : s ≠ 0) (hr : 0 ≤ R) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, WeightScale s (Fintype.card ι) L R η ∧
      ∀ {Q X : ℕ} {I : ι → Segment} {M : ι → ℝ}, Setup Q X I M α s D L ρ η →
      Estimable P Q I α s L R ρ η := by
  filter_upwards [weight_scale_eventually P s (Fintype.card ι) hr hη,
    estimates_eventually ι P li hs (abs_nonneg D) hr hη] with L g h
  exact ⟨g, fun {_ _ _ _} z _ hq hc _ hj => h (z.origin hj hq hc g)⟩

end BeyondBox.LocalAssembly
