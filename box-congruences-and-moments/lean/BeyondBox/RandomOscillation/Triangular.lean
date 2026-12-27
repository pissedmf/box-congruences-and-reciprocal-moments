module

public import BeyondBox.ProductDensity.Bands
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Densities of successive products and their conditional interior laws
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped ProbabilityTheory

variable {n l : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

abbrev blockInput (μ : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

/-- A product of absolutely continuous probability measures is absolutely
continuous with respect to ordinary finite-dimensional volume. -/
lemma blockInput_ac (hμ : μ ≪ volume) (n : ℕ) :
    blockInput μ n ≪ volume := by
  induction n with
  | zero =>
    unfold blockInput
    rw [Measure.pi_of_empty, Measure.volume_pi_eq_dirac]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)
    have h1 : MeasurePreserving e (blockInput μ (n+1)) (μ.prod (blockInput μ n)) :=
      measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last n)
    have h2 : MeasurePreserving e volume
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)
    have hu := (hμ.prod ih).map e.symm.measurable
    rw [(MeasurePreserving.symm e h1).map_eq, (MeasurePreserving.symm e h2).map_eq] at hu
    exact hu

def extend (x : Fin n → ℝ) (k : ℕ) : ℝ := if hk : k < n then x ⟨k,hk⟩ else 1

def successive (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  path (extend x) (i.val + 1)

lemma measurable_successive : Measurable (successive (n := n)) := by
  unfold successive path
  refine Measurable.of_eval fun i => Finset.measurable_prod _ fun k _ => ?_
  unfold extend
  split
  · exact measurable_pi_apply _
  · exact measurable_const

def ratios (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  y i / (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 1)

lemma ratios_differentiable {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) :
    DifferentiableAt ℝ ratios y := by
  apply differentiableAt_pi.mpr
  intro i
  unfold ratios
  split
  · rename_i hi
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hd : DifferentiableAt ℝ (fun x : Fin n → ℝ => (x j)⁻¹) y :=
      (differentiableAt_inv_iff.mpr (hy j).ne').comp y (differentiableAt_apply j y)
    simp only [div_eq_mul_inv]
    exact (differentiableAt_apply (𝕜 := ℝ) i y).mul hd
  · simpa using (differentiableAt_apply (𝕜 := ℝ) i y)

lemma extend_pos {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (k : ℕ) : 0 < extend x k := by
  unfold extend
  split
  · exact hx _
  · exact one_pos

lemma successive_pos {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (i : Fin n) :
    0 < successive x i := by
  unfold successive path
  exact prod_pos fun k _ => extend_pos hx k

lemma ratios_left {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) : ratios (successive x) = x := by
  funext i
  have he : extend x i.val = x i := dite_eq_left i.isLt
  have hp : 0 < path (extend x) i.val := prod_pos fun _ _ => extend_pos hx _
  have hprod : successive x i = path (extend x) i.val * x i := by
    unfold successive path
    rw [prod_range_succ, he]
  unfold ratios
  rw [hprod]
  split
  · rename_i hi
    have hprev : successive x ⟨i.val-1, by omega⟩ = path (extend x) i.val := by
      simp only [successive, Nat.sub_add_cancel hi]
    rw [hprev, mul_div_cancel_left₀ _ hp.ne']
  · rename_i hi
    have h0 : i.val = 0 := by omega
    simp [h0, path]

lemma blockInput_pos (hp : ∀ᵐ u ∂μ, 0 < u) (n : ℕ) :
    ∀ᵐ x ∂blockInput μ n, ∀ i, 0 < x i :=
  eventually_all.mpr fun _ => Measure.tendsto_eval_ae_ae.eventually hp

/-- The inverse ratio map carries a null set to a null set on the positive
orthant. This proves absolute continuity without evaluating a Jacobian. -/
lemma successive_ac (hμ : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u) (n : ℕ) :
    (blockInput μ n).map successive ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h0
  rw [Measure.map_apply measurable_successive hs]
  let A := s ∩ {y | ∀ i, 0 < y i}
  have ha : volume A = 0 := measure_mono_null Set.inter_subset_left h0
  have hd : DifferentiableOn ℝ ratios A :=
    fun _ hy => (ratios_differentiable hy.2).differentiableWithinAt
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd ha
  have hm : successive ⁻¹' s ≤ᵐ[blockInput μ n] ratios '' A := by
    filter_upwards [blockInput_pos hp n] with x hx
    intro h
    exact ⟨successive x, ⟨h, successive_pos hx⟩, ratios_left hx⟩
  exact nonpos_iff_eq_zero.mp ((measure_mono_ae hm).trans (blockInput_ac hμ n hi).le)

def unpack (l : ℕ) : (Fin (l+1) → ℝ) ≃ᵐ ℝ × (Fin l → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last l)

/-- Split off the endpoint from the successive products. -/
def block (x : Fin (l+1) → ℝ) := unpack l (successive x)

lemma block_fst (x : Fin (l+1) → ℝ) : (block x).1 = path (extend x) (l+1) := rfl

lemma block_snd (x : Fin (l+1) → ℝ) (i : Fin l) :
    (block x).2 i = path (extend x) (i.val+1) := by
  change successive x ((Fin.last l).succAbove i) = _
  rw [Fin.succAbove_last_apply]
  rfl

lemma measurable_block : Measurable (block (l := l)) :=
  (unpack l).measurable.comp measurable_successive

abbrev blockLaw (μ : Measure ℝ) (l : ℕ) :=
  (blockInput μ (l+1)).map block

lemma blockLaw_ac (hμ : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u) (l : ℕ) :
    blockLaw μ l ≪ (volume : Measure ℝ).prod (volume : Measure (Fin l → ℝ)) := by
  have h : MeasurePreserving (unpack l) volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin l → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last l)
  have hac := (successive_ac hμ hp (l+1)).map (unpack l).measurable
  rw [h.map_eq, Measure.map_map (unpack l).measurable measurable_successive] at hac
  exact hac

/-- Absolute continuity of the joint law gives conditional densities.
Replace volume on the second space by an equivalent finite measure before
applying the finite-kernel absolute continuity theorem. -/
theorem conditional_ac (hμ : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u) (l : ℕ) :
    ∀ᵐ u ∂(blockLaw μ l).fst, (blockLaw μ l).condKernel u ≪ volume := by
  let γ := blockLaw μ l
  obtain ⟨ν,hν,h1,h2⟩ := exists_isFiniteMeasure_absolutelyContinuous
    (volume : Measure (Fin l → ℝ))
  have h : γ.fst ⊗ₘ γ.condKernel ≪ (volume : Measure ℝ) ⊗ₘ Kernel.const ℝ ν := by
    rw [γ.disintegrate γ.condKernel, Measure.compProd_const]
    exact (blockLaw_ac hμ hp l).trans (Measure.AbsolutelyContinuous.rfl.prod h1)
  filter_upwards [h.kernel_of_compProd] with u hu
  exact hu.trans h2

end BeyondBox.RandomOscillation
