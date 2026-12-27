module

public import BeyondBox.TwistDirections.Extension
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The residue calculation and the limiting profile measure
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology ENNReal

variable {n : ℕ} {P : Type*}

/-- The exponents of the good part are indexed by irreducible factors. -/
def exponents (m : P → Fin n → ℕ) (X : ℝ) (p : P) (i : Fin n) : ℝ :=
  Real.log (m p i) / Real.log X

def term (m : P → Fin n → ℕ) (w : P → ℝ) (s : Fin n → ℝ) (p : P) : ℝ :=
  w p * ∏ i, Real.exp (-s i * Real.log (m p i))

/-- Inputs at the level of the Euler product. The meromorphic factors are
recorded only on the positive real axis, with the pole moved to zero. -/
structure Factorization (m : P → Fin n → ℕ) (w : P → ℝ) (C : ℝ) where
  B : (Fin n → ℝ) → ℝ
  z : Fin n → ℝ → ℝ
  residue : Fin n → ℝ
  positive : 0 < B 0
  posRes : ∀ i, 0 < residue i
  regular : ContinuousAt B 0
  pole : ∀ i, Tendsto (fun s => s * z i s) (𝓝[>] 0) (𝓝 (residue i))
  series : ∀ s, (∀ i, 0 < s i) → HasSum (term m w s) (B s * ∏ i, z i (s i))
  constant_eq : C = B 0 * ∏ i, residue i

variable {C : ℝ} {w : P → ℝ} {m : P → Fin n → ℕ}

theorem Factorization.constant_pos (F : Factorization m w C) : 0 < C := by
  rw [F.constant_eq]
  exact mul_pos F.positive (prod_pos fun i _ => F.posRes i)

def ray (u : Fin n → ℝ) (X : ℝ) (i : Fin n) := u i / Real.log X

theorem ray_pos {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) {X : ℝ} (hX : 1 < X) :
    ∀ i, 0 < ray u X i := fun i => div_pos (hu i) (Real.log_pos hX)

theorem ray_tendsto {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) (i : Fin n) :
    Tendsto (fun X => ray u X i) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop Real.tendsto_log_atTop,
      (eventually_gt_atTop (1:ℝ)).mono fun _ hX => ray_pos hu hX i⟩

theorem Factorization.laplace (F : Factorization m w C) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) :
    Tendsto (fun X => (∑' p, term m w (ray u X) p) / Real.log X ^ n) atTop
      (𝓝 (C * ∏ i, (u i)⁻¹)) := by
  have hB : Tendsto (fun X => F.B (ray u X)) atTop (𝓝 (F.B 0)) :=
    F.regular.tendsto.comp (tendsto_pi_nhds.mpr fun i => (ray_tendsto hu i).mono_right
      nhdsWithin_le_nhds)
  have hZ : Tendsto (fun X => ∏ i, ray u X i * F.z i (ray u X i)) atTop
      (𝓝 (∏ i, F.residue i)) := tendsto_finsetProd _ fun i _ =>
        (F.pole i).comp (ray_tendsto hu i)
  rw [F.constant_eq]
  refine ((hB.mul hZ).mul_const _).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  rw [(F.series _ (ray_pos hu hX)).tsum_eq, prod_mul_distrib, prod_inv_distrib]
  have he : ∏ i, ray u X i = (∏ i, u i) / Real.log X ^ n := by
    simp [ray, prod_div_distrib]
  rw [he]
  have hp : 0 < ∏ i, u i := prod_pos fun i _ => hu i
  have hl := Real.log_pos hX
  field_simp

def profileMeasure (m : P → Fin n → ℕ) (w : P → ℝ) (X : ℝ) : Measure (Fin n → ℝ) :=
  ENNReal.ofReal (Real.log X ^ n)⁻¹ •
    Measure.sum (fun p => ENNReal.ofReal (w p) • Measure.dirac (exponents m X p))

def law (n : ℕ) (C : ℝ) : Measure (Fin n → ℝ) :=
  ENNReal.ofReal C • volume.restrict (orthant n)

theorem moment_eq_term (k : Fin n → ℕ) (X : ℝ) (p : P) :
    w p * moment k (exponents m X p) = term m w (ray (fun i => (k i : ℝ)+1) X) p := by
  unfold moment term exponents ray
  congr 1
  apply prod_congr rfl
  intro i _
  congr 1
  ring

theorem Factorization.moments [Countable P] (F : Factorization m w C)
    (hw : ∀ p, 0 ≤ w p) (k : Fin n → ℕ) :
    Tests (profileMeasure m w) (law n C) (moment k) := by
  let u := fun i => (k i : ℝ)+1
  have hu : ∀ i, 0 < u i := by intro i; unfold u; positivity
  refine ⟨(integrable_moment k).smul_measure ENNReal.ofReal_ne_top, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    refine (F.series _ (ray_pos hu hX)).summable.congr fun p => ?_
    rw [ENNReal.toReal_ofReal (hw p), Real.norm_eq_abs, abs_of_pos (moment_pos k _),
      moment_eq_term]
  · rw [law, integral_smul_measure, ENNReal.toReal_ofReal F.constant_pos.le,
      smul_eq_mul, integral_moment]
    refine (F.laplace hu).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
    have hlog := Real.log_pos hX
    rw [profileMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), div_eq_inv_mul]
    congr 1
    apply tsum_congr
    intro p
    rw [ENNReal.toReal_ofReal (hw p), smul_eq_mul, moment_eq_term]

theorem exponents_nonneg {X : ℝ} (hX : 1 < X) (p : P) :
    exponents m X p ∈ orthant n := by
  intro i
  have hlog : 0 ≤ Real.log (m p i) := by
    rcases Nat.eq_zero_or_pos (m p i) with hz|hp
    · simp [hz]
    · exact Real.log_nonneg (by exact_mod_cast hp)
  exact div_nonneg hlog (Real.log_pos hX).le

theorem profile_support [Countable P] :
    ∀ᶠ X in atTop, ∀ᵐ t ∂profileMeasure m w X, t ∈ orthant n := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  unfold profileMeasure
  apply Measure.ae_smul_measure
  exact Measure.ae_sum_iff.mpr fun p =>
    Measure.ae_smul_measure ((ae_dirac_iff (show MeasurableSet (orthant _) from measurableSet_Ici)).mpr (exponents_nonneg hX p)) _

theorem Factorization.jordan [Countable P] (F : Factorization m w C)
    (hw : ∀ p, 0 ≤ w p) {D : Set (Fin n → ℝ)}
    (hD : IsCompact D) (hD' : D ⊆ orthant n) (hbd : volume (frontier D) = 0) :
    Tendsto (fun X => (profileMeasure m w X).real D) atTop (𝓝 (C * volume.real D)) := by
  have : IsFiniteMeasureOnCompacts (law n C) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have hs : ∀ᵐ t ∂law n C, t ∈ orthant n :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ici) _
  have hl : law n C (frontier D) = 0 := by
    rw [law, smul_apply, Measure.restrict_apply isClosed_frontier.measurableSet,
      measure_mono_null Set.inter_subset_left hbd, smul_zero]
  have ht := tendsto_jordan (μ := profileMeasure m w) (ν := law n C) (fun f hf hfs => by
    have hh := compact_tests profile_support hs (F.moments hw) hf hfs
    exact ⟨hh.source, hh.limit⟩) hD hl
  have he : (law n C D).toReal = C * volume.real D := by
    rw [law, smul_apply, Measure.restrict_apply hD.measurableSet, Set.inter_eq_self_of_subset_left hD',
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal F.constant_pos.le]
    rfl
  rw [← he]
  exact (ENNReal.tendsto_toReal hD.measure_lt_top.ne).comp ht

end BeyondBox.TwistDirections
