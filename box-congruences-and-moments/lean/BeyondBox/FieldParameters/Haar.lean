module

public import BeyondBox.FieldParameters.Rows
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Identifying the local limits with integrals on primitive vectors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter MeasureTheory
open scoped Topology ENNReal

variable {X Ω : Type*} [MeasurableSpace Ω] {F : Local X} {R : Refinement F}
    {p : Nat.Primes} {μ : Measure Ω} {f : Ω → ℝ} {b : ℕ} {θ : ℝ} {G : Region θ}

/-- A primitive, unbranched local domain with its restricted (unnormalised)
Haar measure. The weights on resolved residue classes agree with the true
local weight, so that almost every point gets its exact value eventually. -/
structure Realization (R : Refinement F) (p : Nat.Primes) (μ : Measure Ω) (f : Ω → ℝ) where
  read : ℕ → Ω → X
  mem : ∀ n y, read n y ∈ F.rows p n
  coherent : ∀ n y, R.parent p n (read (n+1) y) = read n y
  measurable : ∀ n x, x ∈ F.rows p n → MeasurableSet {y | read n y = x}
  mass : ∀ n x, x ∈ F.rows p n → μ.real {y | read n y = x} = F.wt p n x
  stabilizes : ∀ᵐ y ∂μ, ∀ᶠ n : ℕ in atTop, F.R p n (read n y) = f y

namespace Realization
variable (U : Realization R p μ f)

def approx (n : ℕ) (y : Ω) := F.R p n (U.read n y)

theorem finite_sum (n : ℕ) :
    U.approx n = fun y ↦ ∑ x ∈ F.rows p n,
      ({z | U.read n z = x} : Set Ω).indicator (fun _ ↦ F.R p n x) y := by
  funext y
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  exact (sum_ite_eq_of_mem _ _ _ (U.mem n y)).symm

theorem increasing (y : Ω) : Monotone fun n ↦ U.approx n y := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  simpa only [U.coherent, approx] using (R.increase p n _ (U.mem (n+1) y)).2

variable [IsFiniteMeasure μ]

theorem integrable_step (n : ℕ) : Integrable (U.approx n) μ := by
  rw [U.finite_sum]
  exact integrable_finsetSum _ fun x hx ↦ (integrable_const _).indicator (U.measurable n x hx)

theorem integral_step (n : ℕ) : (∫ y, U.approx n y ∂μ) = F.integral p n := by
  rw [U.finite_sum, integral_finsetSum]
  · refine sum_congr rfl fun x hx ↦ ?_
    rw [integral_indicator_const _ (U.measurable n x hx), U.mass n x hx, smul_eq_mul]
  · exact fun x hx ↦ (integrable_const _).indicator (U.measurable n x hx)

include U in
theorem integral (D : DepthRows F) (H : Local.Bounds F b G) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Integrable f μ ∧ F.limitI p = ∫ y, f y ∂μ := by
  have hp (n : ℕ) : 0 ≤ᵐ[μ] U.approx n :=
    ae_of_all μ fun y ↦ (F.pos p n _ (U.mem n y)).2.le
  have ht : ∀ᵐ y ∂μ, Tendsto (fun n ↦ U.approx n y) atTop (𝓝 (f y)) := by
    filter_upwards [U.stabilizes] with y hy
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hy)
  have hm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (U.integrable_step n).aestronglyMeasurable) ht
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [ht] with y hy
    exact ge_of_tendsto' hy fun n ↦ (F.pos p n _ (U.mem n y)).2.le
  have hv : Tendsto (fun n ↦ ∫⁻ y, ENNReal.ofReal (U.approx n y) ∂μ)
      atTop (𝓝 (∫⁻ y, ENNReal.ofReal (f y) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (U.integrable_step n).aemeasurable.ennreal_ofReal)
      (ae_of_all μ fun y _ _ h ↦ ENNReal.ofReal_le_ofReal (U.increasing y h)) ?_
    filter_upwards [ht] with y hy using ENNReal.tendsto_ofReal hy
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (U.integrable_step _) (hp _),
    U.integral_step] at hv
  have he := tendsto_nhds_unique hv
    (ENNReal.tendsto_ofReal (Local.integral_limit D R H h0 h1 p))
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩, ?_⟩
  · rw [he]
    exact ENNReal.ofReal_lt_top
  · have hi : 0 < F.limitI p := (D.positive_mean p 0 (f := F.R p 0)
      (fun _ hx ↦ (F.pos _ _ _ hx).2)).trans_le (le_ciSup (Local.integral_upper D H h0 h1 p) 0)
    rw [integral_eq_lintegral_of_nonneg_ae hn hm, he, ENNReal.toReal_ofReal hi.le]

end Realization

def localWeight (B : ℕ) (p : Nat.Primes) (v d : ℕ) : ℝ :=
  (p.val : ℝ) ^ (2 * ((v : ℝ) - d) / B)

theorem euler_integral {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)]
    (M : ∀ p, Measure (Y p)) [∀ p, IsFiniteMeasure (M p)]
    (B : ℕ) (v d : ∀ p, Y p → ℕ) (U : ∀ p,
      Realization R p (M p) (fun y ↦ localWeight B p (v p y) (d p y)))
    (D : DepthRows F) (H : Local.Bounds F b G) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    F.eulerI = ∏' p, ∫ y, localWeight B p (v p y) (d p y) ∂M p := by
  exact congrArg (fun g : Nat.Primes → ℝ ↦ ∏' p, g p)
    (funext fun p ↦ ((U p).integral D H h0 h1).2)

end BeyondBox.FieldParameters
