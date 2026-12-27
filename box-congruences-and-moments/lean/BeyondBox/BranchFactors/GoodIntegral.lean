module

public import BeyondBox.BranchFactors.Bad
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import BeyondBox.BranchFactors.Mass

/-!
# Integrability of the actual local correction on unbranched primitive vectors
-/

@[expose] public section

noncomputable section

section

open MeasureTheory Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p b C : ℝ}

/-- The measure is the restriction of the primitive measure to the
complement of the branch locus. No normalization to probability is needed. -/
theorem weighted_integrable (hp : 2 ≤ p) (hb : b < 1)
    {k : Ω → ℕ} (hk : Measurable k)
    (hm : ∀ n : ℕ, μ.real {x | n ≤ k x} ≤ C * p ^ (-(n:ℝ)))
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (h : ∀ x, ‖f x‖ ≤ p ^ (b * k x)) :
    Integrable f μ := by
  let S := fun n : ℕ => {x | k x = n}
  have hs : ∀ n, MeasurableSet (S n) := fun n => hk (measurableSet_singleton n)
  have hu : (⋃ n, S n) = Set.univ := by ext; simp [S]
  have ht : ∀ n, μ.real (S n) ≤ C * p ^ (-(n:ℝ)) := fun n =>
    (measureReal_mono (show S n ⊆ {x | n ≤ k x} from fun _ hx => Eq.ge hx)).trans (hm n)
  have he : ∀ n x, x ∈ S n → ‖f x‖ ≤ p ^ (b * n) := by
    intro n x hx
    rw [← (show k x = n from hx)]
    exact h x
  have hi : ∀ n, IntegrableOn f (S n) μ := by
    intro n
    apply (integrable_const (p ^ (b * n))).mono' hf.restrict
    exact (ae_restrict_iff' (hs n)).mpr (Eventually.of_forall fun x hx => he n x hx)
  have hw : ∀ n : ℕ, (∫ x in S n, ‖f x‖ ∂μ) ≤ μ.real (S n) * p ^ (b * n) := by
    intro n
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_of_nonneg (fun _ _ => norm_nonneg _) (he n)
      (integrable_const _)
  have hz := (depth_integrable hp hb ht hw (fun _ => integral_nonneg
    (fun _ => norm_nonneg _))).1
  simpa only [hu,integrableOn_univ] using integrableOn_iUnion_of_summable_integral_norm hi hz

def localWeight (p ω : ℝ) (v d : Ω → ℕ) (x : Ω) :=
  p ^ (ω * ((v x:ℝ) - d x))

theorem local_integral [NeZero μ] (hp : 2 ≤ p) {m : ℕ} {ω : ℝ} (hw : 0 ≤ ω)
    (hb : ω * m < 1) {k : Ω → ℕ} (hk : Measurable k)
    (hm : ∀ n : ℕ, μ.real {x | n ≤ k x} ≤ C * p ^ (-(n:ℝ)))
    {v d : Ω → ℕ} (hv : ∀ x, v x ≤ m * k x)
    (hf : AEStronglyMeasurable (localWeight p ω v d) μ) :
    Integrable (localWeight p ω v d) μ ∧ 0 < ∫ x, localWeight p ω v d x ∂μ := by
  have hp' : 0 < p := by linarith
  have hl : ∀ x, 0 < localWeight p ω v d x := fun x => rpow_pos_of_pos hp' _
  have hi : Integrable (localWeight p ω v d) μ := by
    apply weighted_integrable hp hb hk hm hf
    intro x
    rw [Real.norm_of_nonneg (hl x).le,localWeight,mul_assoc]
    apply rpow_le_rpow_of_exponent_le (by linarith)
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg _)).trans
      (by exact_mod_cast hv x)) hw
  refine ⟨hi,(integral_pos_iff_support_of_nonneg (fun x => (hl x).le) hi).mpr ?_⟩
  have hs : Function.support (localWeight p ω v d) = Set.univ := by
    ext x
    simp [Function.mem_support,(hl x).ne']
  rw [hs]
  exact Measure.measure_univ_pos.mpr (NeZero.ne μ)

end BeyondBox.BranchFactors

end

/-!
## Computing the good-prime integral by disjoint depth strata
-/

section

open Finset MeasureTheory Real
open scoped Classical

namespace BeyondBox.BranchFactors

open scoped Function

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p ω : ℝ} {m : ℕ} {f : Ω → ℝ}

/-- Unconditioned Haar masses and the stratification by branch orbit and
exact depth n+2. The last field is the good-prime tame rule on the stratum. -/
structure GoodStrata (μ : Measure Ω) (f : Ω → ℝ) (p ω : ℝ) (c : ι → Pattern m)
    (roots : ι → ℕ) where
  primitive : μ.real Set.univ = 1 - p^(-2:ℝ)
  cell : ι × ℕ → Set Ω
  measurable : ∀ j, MeasurableSet (cell j)
  disjoint : Pairwise (Disjoint on cell)
  mass : ∀ i n, μ.real (cell (i,n)) = roots i * exactDepth p (n+2)
  shallow : ∀ x, x ∉ ⋃ j, cell j → f x = 1
  deep : ∀ i n, ∀ x ∈ cell (i,n),
    f x = p ^ (ω * (((c i).index:ℝ) * ↑(n+2) - (c i).powerIndex (n+2)))

namespace GoodStrata

variable {c : ι → Pattern m} {roots : ι → ℕ} (D : GoodStrata μ f p ω c roots)

omit [Fintype ι] [IsFiniteMeasure μ] in
theorem cell_value (hp : 2 ≤ p) (i : ι) (n : ℕ) :
    (∫ x in D.cell (i,n), f x - 1 ∂μ) =
    (1-p⁻¹)^2 * (roots i:ℝ) * branchSeries p ω (c i).index (c i).powerIndex n := by
  let w := p ^ (ω * (((c i).index:ℝ) * ↑(n+2) - (c i).powerIndex (n+2)))
  have he : Set.EqOn (fun x => f x - 1) (fun _ => w - 1) (D.cell (i,n)) :=
    fun x hx => congrArg (· - 1) (D.deep i n x hx)
  rw [setIntegral_congr_fun (D.measurable _) he,setIntegral_const,smul_eq_mul,
    D.mass,exactDepth_eq hp]
  unfold w branchSeries excess
  ring

include D in
theorem evaluate (hp : 2 ≤ p) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = goodIntegral p ω c roots := by
  have hi : Integrable (fun x => f x - 1) μ := hf.sub (integrable_const _)
  have he : (∫ x, f x - 1 ∂μ) = (∫ x in ⋃ j, D.cell j, f x - 1 ∂μ) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => sub_eq_zero.mpr
      (D.shallow x hx))).symm
  have hs := hasSum_integral_iUnion D.measurable D.disjoint hi.integrableOn
  rw [← hs.tsum_eq,hs.summable.tsum_prod,tsum_fintype] at he
  simp_rw [D.cell_value hp,tsum_mul_left,mul_assoc ((1-p⁻¹)^2)] at he
  rw [← mul_sum] at he
  rw [integral_sub hf (integrable_const _),integral_const,smul_eq_mul,mul_one,
    D.primitive] at he
  exact sub_eq_iff_eq_add'.mp he

end GoodStrata

end BeyondBox.BranchFactors

end

/-!
## Passing from nested projective lifts to exact-depth strata
-/

section

open Finset MeasureTheory Real
open scoped Classical

namespace BeyondBox.BranchFactors

open scoped Function

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p ω : ℝ} {m : ℕ} {f : Ω → ℝ}

/-- Nested sets of lifts at depths n+2. -/
structure Towers (μ : Measure Ω) (p : ℝ) (roots : ι → ℕ) where
  set : ι → ℕ → Set Ω
  measurable : ∀ i n, MeasurableSet (set i n)
  mass : ∀ i n, μ.real (set i n) = roots i * atLeast p (n+2)
  nested : ∀ i, Antitone (set i)
  disjoint : Pairwise (Disjoint on fun i => set i 0)

namespace Towers

variable {roots : ι → ℕ} (D : Towers μ p roots)

def exactCell (x : ι × ℕ) := D.set x.1 x.2 \ D.set x.1 (x.2+1)

omit [Fintype ι] in
theorem exactCell_mass (i : ι) (n : ℕ) :
    μ.real (D.exactCell (i,n)) = roots i * exactDepth p (n+2) := by
  unfold exactCell
  rw [measureReal_sdiff (D.nested i (Nat.le_succ n)) (D.measurable i _),
    D.mass,D.mass,exactDepth,mul_sub]

omit [Fintype ι] [IsFiniteMeasure μ] in
theorem exactCell_disjoint : Pairwise (Disjoint on D.exactCell) := by
  rintro ⟨i,n⟩ ⟨j,k⟩ h
  apply Set.disjoint_left.mpr
  intro x hx hy
  by_cases h' : i = j
  · subst j
    have hn : n ≠ k := fun he => h (by rw [he])
    rcases lt_or_gt_of_ne hn with hnk|hkn
    · exact hx.2 (D.nested i hnk hy.1)
    · exact hy.2 (D.nested i hkn hx.1)
  · exact Set.disjoint_left.mp (D.disjoint h')
      (D.nested i (Nat.zero_le n) hx.1) (D.nested j (Nat.zero_le k) hy.1)

def strata (c : ι → Pattern m)
    (hμ : μ.real Set.univ = 1 - p ^ (-2:ℝ))
    (hlo : ∀ x, x ∉ ⋃ j, D.exactCell j → f x = 1)
    (hhi : ∀ i n, ∀ x ∈ D.exactCell (i,n), f x =
      p ^ (ω * (((c i).index:ℝ) * ↑(n+2) - (c i).powerIndex (n+2)))) :
    GoodStrata μ f p ω c roots where
  primitive := hμ
  cell := D.exactCell
  measurable := fun _ => (D.measurable _ _).diff (D.measurable _ _)
  disjoint := D.exactCell_disjoint
  mass := D.exactCell_mass
  shallow := hlo
  deep := hhi

end Towers

end BeyondBox.BranchFactors

end
