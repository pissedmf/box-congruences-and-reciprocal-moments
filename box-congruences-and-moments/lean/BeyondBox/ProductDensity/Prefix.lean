module

public import BeyondBox.ProductDensity.Paths
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Uniform and iid digit cylinders
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Topology

variable {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]

def uniformDigits (D : Type*) [Fintype D] [MeasurableSpace D] : Measure D :=
  Measure.uniformOfFinset Finset.univ

instance [Nonempty D] : IsProbabilityMeasure (uniformDigits D) := by
  refine ⟨?_⟩
  rw [uniformDigits, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self (by positivity) (by finiteness)

theorem uniform_mass (d : D) :
    (uniformDigits D).real {d} = (Fintype.card D : ℝ)⁻¹ := by
  simp [uniformDigits, Measure.real]

omit [Fintype D] in
theorem cylinder_mass (τ : Measure D) [IsProbabilityMeasure τ] (n : ℕ) (w : Fin n → D) :
    (Measure.infinitePi (fun _ : ℕ ↦ τ)).real (cyl n w) = ∏ i, τ.real {w i} := by
  let r (d : ℕ → D) := fun i : Fin n ↦ d i
  have he : cyl n w = r ⁻¹' {w} := by ext d; simp [cyl, r, funext_iff]
  have hm : Measurable r := Measurable.of_eval fun i ↦ measurable_pi_apply _
  rw [he, ← map_measureReal_apply hm (measurableSet_singleton w),
    show (Measure.infinitePi (fun _ : ℕ ↦ τ)).map r = Measure.infinitePi (fun _ : Fin n ↦ τ)
      from Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ τ) Fin.val_injective]
  simp only [Measure.real, Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod]

omit [Fintype D] in
theorem iid_prefix {τ : Measure D} [IsProbabilityMeasure τ] {p : ℝ} (hp : 0 < p)
    (hmax : ∀ d, τ.real {d} ≤ p) :
    Prefix (Measure.infinitePi (fun _ : ℕ ↦ τ)) 1 (-Real.log p) := by
  intro n w
  rw [cylinder_mass, one_mul, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hp]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i ↦ τ.real {w i}) (g := fun _ ↦ p) (fun _ _ ↦ measureReal_nonneg) (fun i _ ↦ hmax (w i))

omit [Fintype D] in
theorem heavy_words {τ : Measure D} [IsProbabilityMeasure τ] {p : ℝ} (hp : 0 < p)
    {d : D} (hd : τ.real {d} = p) (k : ℕ) :
    ∃ w : Fin k → D, Real.exp (-(-Real.log p)*k) ≤
      (Measure.infinitePi (fun _ : ℕ ↦ τ)).real (cyl k w) := by
  refine ⟨fun _ ↦ d, ?_⟩
  rw [cylinder_mass, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hp]
  simp [hd]

theorem uniform_prefix [Nonempty D] :
    Prefix (Measure.infinitePi (fun _ : ℕ ↦ uniformDigits D)) 1 (Real.log (Fintype.card D)) := by
  have h := iid_prefix (τ := uniformDigits D)
    (show 0 < (Fintype.card D : ℝ)⁻¹ by positivity) (fun d ↦ (uniform_mass d).le)
  simpa only [Real.log_inv, neg_neg] using h

end BeyondBox.ProductDensity
