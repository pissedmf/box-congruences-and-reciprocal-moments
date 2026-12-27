module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import BeyondBox.TwistAsymptotic.Scale

/-!
# Volumes of logarithmic simplices
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped ENNReal Topology

/-- The total exponent of the good part of the square divisor. -/
def total {n : ℕ} (x : Fin n → ℝ) := ∑ i, x i

/-- Nonnegative logarithmic coordinates of prescribed total size. -/
def simplex (n : ℕ) (L : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ total x ≤ L}

variable {n : ℕ} {L : ℝ}

theorem continuous_total : Continuous (total (n := n)) := by
  unfold total
  fun_prop

theorem isClosed_simplex : IsClosed (simplex n L) := by
  unfold simplex
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const
    (continuous_apply i)).inter (isClosed_le continuous_total continuous_const)

theorem simplex_bound (x : Fin n → ℝ) (hx : x ∈ simplex n L) (i : Fin n) :
    x i ≤ L := (single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)).trans hx.2

theorem isCompact_simplex : IsCompact (simplex n L) := by
  exact (isCompact_Icc (a := fun _ : Fin n => (0 : ℝ)) (b := fun _ => L)).of_isClosed_subset
    isClosed_simplex fun x hx => ⟨hx.1, simplex_bound x hx⟩

theorem total_insert (i : Fin (n+1)) (u : ℝ) (x : Fin n → ℝ) :
    total (i.insertNth u x) = u + total x := by
  simp [total, i.sum_univ_succAbove]

theorem insert_simplex (i : Fin (n+1)) (u : ℝ) (x : Fin n → ℝ) :
    i.insertNth u x ∈ simplex (n+1) L ↔
      0 ≤ u ∧ (∀ j, 0 ≤ x j) ∧ u + total x ≤ L := by
  simp [simplex, total_insert, i.forall_iff_succAbove, and_assoc]

theorem volume_fibers {s : Set (Fin (n+1) → ℝ)} (hs : MeasurableSet s)
    (i : Fin (n+1)) :
    volume s = ∫⁻ x : Fin n → ℝ, volume {u : ℝ | i.insertNth u x ∈ s} := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  rw [← h.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm (h.measurable hs)]
  rfl

private theorem simplex_integral (n : ℕ) (hL : 0 ≤ L) :
    (∫⁻ u in Set.Icc 0 L, ENNReal.ofReal ((L-u)^n / n.factorial)) =
      ENNReal.ofReal (L^(n+1) / (n+1).factorial) := by
  have hfi : IntegrableOn (fun u => (L-u)^n / (n.factorial : ℝ)) (Set.Icc 0 L) :=
    (by fun_prop : Continuous (fun u => (L-u)^n / (n.factorial : ℝ))).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hfi, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n), sub_self, sub_zero, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  · congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) _) (Nat.cast_nonneg _)

/-- Slicing in one coordinate yields the exact Lebesgue volume in every dimension. -/
theorem volume_simplex (n : ℕ) (hL : 0 ≤ L) :
    volume (simplex n L) = ENNReal.ofReal (L^n / n.factorial) := by
  induction n generalizing L with
  | zero =>
    have he : simplex 0 L = Set.univ.pi (fun _ => Set.univ) := by
      ext x
      simp [simplex, total, hL]
    rw [he, volume_pi_pi]
    simp
  | succ n ih =>
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
    rw [← h.measure_preimage isClosed_simplex.measurableSet.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply (h.measurable isClosed_simplex.measurableSet),
      ← simplex_integral n hL, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun u => ?_
    change volume {x : Fin n → ℝ | (0 : Fin (n+1)).insertNth u x ∈ simplex (n+1) L} = _
    by_cases hu : u ∈ Set.Icc 0 L
    · rw [Set.indicator_of_mem hu, ← ih (sub_nonneg.mpr hu.2)]
      congr 1
      ext x
      rw [Set.mem_ofPred_eq, insert_simplex]
      simp only [hu.1, true_and, simplex, Set.mem_ofPred_eq, le_sub_iff_add_le']
    · rw [Set.indicator_of_notMem hu, ← measure_empty (μ := volume (α := Fin n → ℝ))]
      congr 1
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hu' := (insert_simplex _ _ _).mp hx
      have ht : 0 ≤ total x := sum_nonneg fun j _ => hu'.2.1 j
      exact hu ⟨hu'.1, le_trans (le_add_of_nonneg_right ht) hu'.2.2⟩

end BeyondBox.TwistDirections

/-!
# The linear-factor correction to the directional volume
-/

open Finset MeasureTheory Filter
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped ENNReal Topology

variable {n : ℕ} {L c : ℝ}

def cap (i : Fin n) (L c : ℝ) : Set (Fin n → ℝ) :=
  simplex n L ∩ {x | c + total x / 2 < 2 * x i}

def region (J : Finset (Fin n)) (L c : ℝ) : Set (Fin n → ℝ) :=
  simplex n L ∩ {x | ∀ i ∈ J, 2 * x i ≤ c + total x / 2}

theorem measurable_cap (i : Fin n) : MeasurableSet (cap i L c) := by
  have ht := continuous_total (n := n)
  exact isClosed_simplex.measurableSet.inter (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem disjoint_caps (h : L ≤ 2 * c) {i j : Fin n} (hne : i ≠ j) :
    Disjoint (cap i L c) (cap j L c) := by
  rw [Set.disjoint_left]
  rintro x ⟨hs, hi⟩ ⟨_, hj⟩
  have hsum : x i + x j ≤ total x := by
    rw [← sum_pair hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hs.1 k
  change c + total x / 2 < 2 * x i at hi
  change c + total x / 2 < 2 * x j at hj
  linarith [hs.2]

private theorem fiber_factor (i : Fin (n+1)) (hc : 0 ≤ c) (x : Fin n → ℝ) :
    volume {u : ℝ | i.insertNth u x ∈ cap i L c} =
      ENNReal.ofReal (4/3) * volume {u : ℝ | i.insertNth u x ∈
        simplex (n+1) (3*L/4-c/2)} := by
  by_cases hx : ∀ j, 0 ≤ x j
  · have ht : 0 ≤ total x := sum_nonneg fun j _ => hx j
    have A : {u : ℝ | i.insertNth u x ∈ cap i L c} =
        Set.Ioc ((2*c + total x)/3) (L-total x) := by
      ext u
      simp only [cap, Set.mem_ofPred_eq, Set.mem_inter_iff, insert_simplex, hx,
        total_insert, Fin.insertNth_apply_same, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨_, _, h⟩, hu⟩
        constructor <;> linarith
      · rintro ⟨ha,hb⟩
        exact ⟨⟨by linarith, fun _ => trivial, by linarith⟩, by linarith⟩
    have B : {u : ℝ | i.insertNth u x ∈ simplex (n+1) (3*L/4-c/2)} =
        Set.Icc 0 ((3*L/4-c/2)-total x) := by
      ext u
      simp [insert_simplex, hx, le_sub_iff_add_le]
    rw [A, B, Real.volume_Ioc, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · simp [cap, insert_simplex, hx]

theorem volume_cap (i : Fin (n+1)) (L : ℝ) (hc : 0 ≤ c) :
    volume (cap i L c) = ENNReal.ofReal (4/3) *
      ENNReal.ofReal (max (3*L/4-c/2) 0 ^ (n+1) / (n+1).factorial) := by
  rw [volume_fibers (measurable_cap i) i]
  simp_rw [fiber_factor i hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← volume_fibers isClosed_simplex.measurableSet i]
  by_cases h : 0 ≤ 3*L/4-c/2
  · rw [max_eq_left h, volume_simplex _ h]
  · have he : simplex (n+1) (3*L/4-c/2) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact h ((sum_nonneg fun i _ => hx.1 i).trans hx.2)
    simp [he, max_eq_right (le_of_not_ge h)]


end BeyondBox.TwistDirections

/-!
# Volume and regularity of the logarithmic region
-/

open Finset MeasureTheory Filter
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology
open BeyondBox.TwistAsymptotic

variable {n : ℕ} {L c : ℝ} {J : Finset (Fin n)}

theorem isClosed_region : IsClosed (region J L c) := by
  have ht := continuous_total (n := n)
  apply isClosed_simplex.inter
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

theorem isCompact_region : IsCompact (region J L c) :=
  isCompact_simplex.of_isClosed_subset isClosed_region Set.inter_subset_left

theorem convex_region : Convex ℝ (region J L c) := by
  rintro x ⟨⟨hx,hx'⟩,hx''⟩ y ⟨⟨hy,hy'⟩,hy''⟩ a b ha hb hab
  have ht : total (a • x + b • y) = a * total x + b * total y := by
    simp [total, sum_add_distrib, mul_sum]
  refine ⟨⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), ?_⟩, ?_⟩
  · rw [ht]
    linarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb,
      congrArg (· * L) hab]
  · intro i hi
    rw [ht, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hx'' i hi) ha, mul_le_mul_of_nonneg_left (hy'' i hi) hb,
      congrArg (· * c) hab]

theorem volume_frontier_region : volume (frontier (region J L c)) = 0 :=
  convex_region.addHaar_frontier _

def cutVolume (n j : ℕ) (L c : ℝ) : ℝ :=
  (L^n - (4 * (j : ℝ) / 3) * max (3*L/4-c/2) 0 ^ n) / (n.factorial : ℝ)

theorem volume_region (J : Finset (Fin (n+1))) (hL : 0 ≤ L) (hl : L ≤ 2*c) :
    volume.real (region J L c) = cutVolume (n+1) J.card L c := by
  have hc : 0 ≤ c := by linarith
  have he : region J L c = simplex (n+1) L \ ⋃ i ∈ J, cap i L c := by
    ext x
    by_cases hx : x ∈ simplex (n+1) L <;> simp [region, cap, hx]
  have hs : (⋃ i ∈ J, cap i L c) ⊆ simplex (n+1) L :=
    Set.iUnion_subset fun i => Set.iUnion_subset fun _ => Set.inter_subset_left
  have hm : MeasurableSet (⋃ i ∈ J, cap i L c) :=
    J.measurableSet_biUnion fun i _ => measurable_cap i
  have hf : volume (simplex (n+1) L) ≠ ⊤ := isCompact_simplex.measure_lt_top.ne
  rw [he, measureReal_sdiff hs hm hf,
    measureReal_biUnion_finset (fun _ _ _ _ h => disjoint_caps hl h)
      (fun i _ => measurable_cap i)
      (fun _ _ => measure_ne_top_of_subset Set.inter_subset_left hf)]
  simp only [measureReal_def, volume_simplex _ hL, volume_cap _ _ hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ L ^ (n+1) / ((n+1).factorial : ℝ)),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 4/3),
    ENNReal.toReal_ofReal (by positivity :
      0 ≤ max (3*L/4-c/2) 0 ^ (n+1) / ((n+1).factorial : ℝ)),
    sum_const, nsmul_eq_mul, cutVolume]
  ring

theorem volume_log_region (J : Finset (Fin (n+1))) (hL : 0 ≤ L) (hl : L ≤ 1/2) :
    volume.real (region J L (1/4)) = poly (n+1) J.card L := by
  rw [volume_region J hL (by linarith)]
  unfold cutVolume poly
  ring_nf


end BeyondBox.TwistDirections
