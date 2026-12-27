module

public import BeyondBox.ApproxPath.Conclusion
public import BeyondBox.ApproxPath.Common
public import BeyondBox.ApproxPath.Exponent
public import BeyondBox.ApproxPath.Program
public import BeyondBox.DigitPath.Gauss
public import BeyondBox.MultiplierMoment.Endpoint
public import BeyondBox.MultiplierMoment.Bias

/-!
# The construction theorem for all close approximants and the four-digit corollary
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory BeyondBox.MultiplierMoment BeyondBox.DigitPath
open scoped Classical

namespace BeyondBox.ApproxPath

/-- C04, Theorem on every sufficiently close approximant. The family is
independent of the dilate, the aspect bounds, the scale exponent and the radius.
Program.approx uses the input ceiling to produce rational approximations. -/
def Construction (b : Ceiling) : Prop :=
    dimH (fullSet b) = 1 ∧
    value (Program.digits b) ∈ fullSet b ∧
    (∀ m : ℕ, |value (Program.digits b)-(Program.approx b m:ℝ)| ≤ (1/2:ℝ)^m) ∧
    (∀ α ∈ fullSet b, α ∈ Set.Ioo (0:ℝ) 1 ∧ ExponentTwo α ∧
      IsGreatest {τ : ℝ | Frequent α τ} 2 ∧ ∀ n, gaussDigit α n ∈ Icc 1 (b.B n)) ∧
    Uniform (fullSet b) ∧
    ∀ σ : ℝ, 0 < σ → σ < 2 → PairLaw (fullSet b) σ

theorem construction_of_variance (hv : VarBound) (b : Ceiling) : Construction b := by
  obtain ⟨hd,hm,hα,hu,hp⟩ := construct biasBound hv endBound b
  refine ⟨hd,?_,Program.error b,?_,hu,hp⟩
  · rw [Program.digits_eq]
    exact hm
  intro α ha
  have he := (hα α ha).2
  obtain ⟨f,hf,_,rfl⟩ := ha
  refine ⟨hf.value_mem,he,sharp_exponent hf (fun _ => min_le_right _ _),?_⟩
  intro n
  rw [hf.digit_eq n]
  obtain ⟨hl,hu⟩ := mem_Icc.mp (hf n)
  exact mem_Icc.mpr ⟨hl,hu.trans (min_le_left _ _)⟩

/-- C04, fixed-alphabet corollary. Program.approx4 is a rational approximation
algorithm with an explicit modulus. -/
def FourDigits : Prop :=
    ENNReal.ofReal 0.78 ≤ dimH fixedSet ∧
    value Program.digits4 ∈ fixedSet ∧
    (∀ m : ℕ, |value Program.digits4-(Program.approx4 m:ℝ)| ≤ (1/2:ℝ)^m) ∧
    (∀ α ∈ fixedSet, α ∈ Set.Ioo (0:ℝ) 1 ∧ ExponentTwo α ∧
      IsGreatest {τ : ℝ | Frequent α τ} 2 ∧
      ∀ n, gaussDigit α n ∈ Icc 1 4) ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ 5/4 → PairLaw fixedSet σ

theorem four_of_variance (hv : VarBound) : FourDigits := by
  obtain ⟨hd,hm,hα,hp⟩ := four biasBound hv
  refine ⟨hd,?_,Program.error4,?_,hp⟩
  · rw [Program.digits4_eq]
    exact hm
  intro α ha
  have he := (hα α ha).2
  obtain ⟨f,hf,_,rfl⟩ := ha
  refine ⟨hf.value_mem,he,sharp_exponent hf (fun n => show 4 ≤ n+4 by omega),
    ?_⟩
  intro n
  rw [hf.digit_eq n]
  exact hf n

end BeyondBox.ApproxPath
