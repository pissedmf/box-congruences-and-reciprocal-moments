module

public import BeyondBox.DivisorBoundary.Arithmetic
public import BeyondBox.DivisorBoundary.Gaussian

/-!
# The classical integer cutoff theorem and a uniform random integer
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology ArithmeticFunction
open scoped Classical

namespace BeyondBox.DivisorBoundary

open BeyondBox.DivisorProfile

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ}

/-- The relative frequency of an arithmetic event among the positive integers up to X. -/
def frequency (X : ℝ) (E : ℕ → Prop) : ℝ :=
  (((Icc 1 ⌊X⌋₊).filter E).card : ℝ) / ⌊X⌋₊

theorem frequency_eq (hu : UniformInteger μ n) :
    ∀ᶠ X in atTop, ∀ E : ℕ → Prop, μ.real {ω | E (n X ω)} = frequency X E := by
  filter_upwards [hu] with X hX E
  let s := (Icc 1 ⌊X⌋₊).filter E
  let B (d : ℕ) := {ω | n X ω = d}
  have he : {ω | E (n X ω)} =ᵐ[μ] ⋃ d ∈ s, B d := by
    filter_upwards [hX.2.1] with ω hw
    constructor
    · exact fun h => Set.mem_iUnion₂.mpr ⟨n X ω,mem_filter.mpr ⟨hw,h⟩,rfl⟩
    · intro h
      obtain ⟨d,hd,h'⟩ := Set.mem_iUnion₂.mp h
      change n X ω = d at h'
      rw [h']
      exact (mem_filter.mp hd).2
  have hd : Set.PairwiseDisjoint (s : Set ℕ) B := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij ((show n X ω = i from hi).symm.trans hj)
  have hb (d : ℕ) (_ : d ∈ s) : MeasurableSet (B d) :=
    measurableSet_eq_fun hX.1 measurable_const
  have hf (d : ℕ) (hs : d ∈ s) : μ.real (B d) = (↑⌊X⌋₊:ℝ)⁻¹ :=
    hX.2.2 d (mem_filter.mp hs).1
  rw [measureReal_congr he, measureReal_biUnion_finset hd hb, sum_congr rfl hf, sum_const,
    nsmul_eq_mul, frequency, div_eq_mul_inv]

def primeZ (X : ℝ) (n : ℕ) := ((cardDistinctFactors n:ℝ) - ell X) / Real.sqrt (ell X)

/-- Erdős and Kac (1940), page 738, distinct-prime specialization.
Their parameter is a / √2 when the standard normal CDF is used. -/
def ErdosKac : Prop :=
  ∀ a : ℝ, Tendsto (fun N : ℕ =>
    (((Icc 1 N).filter (fun d =>
      (cardDistinctFactors d:ℝ) < ell N + a * Real.sqrt (ell N))).card : ℝ) / N)
    atTop (𝓝 (normalCDF a))

theorem floor_ell {X : ℝ} (hX : 2 ≤ X) :
    ell ⌊X⌋₊ ≤ ell X ∧ ell X ≤ ell ⌊X⌋₊ + 1 := by
  let N := (↑⌊X⌋₊:ℝ)
  have hN : 2 ≤ N := by
    have hn : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
    unfold N
    exact_mod_cast hn
  have hNX : N ≤ X := Nat.floor_le (by linarith)
  have hXN : X ≤ N ^ 2 := by
    have h : X < N+1 := Nat.lt_floor_add_one X
    nlinarith
  have hn₁ : 0 < Real.log N := Real.log_pos (by linarith)
  have hxp := Real.log_pos (show 1 < X by linarith)
  refine ⟨Real.log_le_log hn₁ (Real.log_le_log (by linarith) hNX),?_⟩
  have hl := Real.log_le_log hxp (Real.log_le_log (by linarith : 0 < X) hXN)
  rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) hn₁.ne'] at hl
  change Real.log (Real.log X) ≤ Real.log (Real.log N) + 1
  linarith [Real.log_two_lt_d9]

theorem center_error {X : ℝ} (hX : 2 ≤ X) (hL : 0 < ell ⌊X⌋₊) (a : ℝ) :
    |(ell X + a * Real.sqrt (ell X)) -
      (ell ⌊X⌋₊ + a * Real.sqrt (ell ⌊X⌋₊))| ≤ 1 + |a| := by
  obtain ⟨hl,hu⟩ := floor_ell hX
  have hs := Real.sqrt_le_sqrt hl
  have ht : Real.sqrt (ell X) ≤ Real.sqrt (ell ⌊X⌋₊) + 1 := by
    nlinarith [Real.sq_sqrt hL.le, Real.sq_sqrt (hL.trans_le hl).le,
      Real.sqrt_nonneg (ell ⌊X⌋₊)]
  rw [add_sub_add_comm, ← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs)]
    exact mul_le_of_le_one_right (abs_nonneg a) (by linarith)

theorem omega_law (hu : UniformInteger μ n) (h : ErdosKac) :
    LawLimit μ (fun X ω => primeZ X (n X ω)) normalCDF := by
  intro a _
  let F (t X : ℝ) := frequency X (fun d =>
    (cardDistinctFactors d:ℝ) < ell ⌊X⌋₊ + t * Real.sqrt (ell ⌊X⌋₊))
  have hf (t : ℝ) : Tendsto (F t) atTop (𝓝 (normalCDF t)) :=
    (h t).comp tendsto_nat_floor_atTop
  apply cdf_control hf normal_continuous
  intro e he
  have hN : Tendsto (fun X : ℝ => (↑⌊X⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have ht := (sqrt_ell_atTop.comp hN).const_mul_atTop he
  filter_upwards [frequency_eq hu, eventually_ge_atTop (2:ℝ),
    (ell_atTop.comp hN).eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (1+|a|))] with X hX hx hL hE
  have h' (t : ℝ) : F t X = μ.real {ω |
      (cardDistinctFactors (n X ω):ℝ) < ell ⌊X⌋₊ + t * Real.sqrt (ell ⌊X⌋₊)} :=
    (hX _).symm
  have hpos := Real.sqrt_pos.mpr (lt_of_lt_of_le hL (floor_ell hx).1)
  obtain ⟨hl,hh⟩ := abs_le.mp (center_error hx hL a)
  change 1+|a| < e * Real.sqrt (ell ⌊X⌋₊) at hE
  rw [h',h']
  constructor
  · refine (sub_le_self _ he.le).trans (measureReal_mono ?_)
    intro ω hw
    simp only [Set.mem_ofPred_eq, primeZ, div_le_iff₀ hpos] at hw ⊢
    linarith
  · refine (measureReal_mono ?_).trans (le_add_of_nonneg_right he.le)
    intro ω hw
    simp only [Set.mem_ofPred_eq, primeZ, div_le_iff₀ hpos] at hw ⊢
    linarith


end BeyondBox.DivisorBoundary
