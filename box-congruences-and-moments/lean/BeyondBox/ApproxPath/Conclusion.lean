module

public import BeyondBox.ApproxPath.Selected
public import BeyondBox.ApproxPath.Pair

/-!
# Uniformity for every close approximant and simultaneous quadratic pair laws
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory BeyondBox.DigitPath BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

/-- The scale exponent depends only on σ. The coefficient and radius may affect
the bound's constant and starting index. -/
def PairLaw (S : Set ℝ) (σ : ℝ) :=
  ∃ ν : ℝ, 0 < ν ∧ ∀ α ∈ S, ∀ s : ℝ, 0 < s → PairSaving α σ ν s

def HasDigits (B : ℕ → ℕ) (α : ℝ) :=
  ∃ f : ℕ → ℕ, (∀ n, f n ∈ Icc 1 (B n)) ∧ α = value f

theorem unrestricted_pair (hb : BiasBound) (hv : VarBound) (b : Ceiling) {σ : ℝ}
    (hs : 0 < σ) (hu : σ < 2) : PairLaw (fullSet b) σ := by
  obtain ⟨k,hfit⟩ := full_fit hs hu
  obtain ⟨ω,hw⟩ := hfit.margin
  refine ⟨ω,hw.pos,?_⟩
  intro α ha s ht
  have h : Six (fullProfile k) α (1/((k:ℝ)+4)) :=
    fun j hj => full_pass hb hv k ha j (sign_info hj).1
  obtain ⟨f,hf,_,rfl⟩ := ha
  exact h.irrational_pair (by positivity) hw
    (denominators hf (fun n => min_le_right _ _)) ht

theorem restricted_pair (hb : BiasBound) (hv : VarBound) {σ : ℝ}
    (hs : 0 < σ) (hu : σ ≤ 5/4) : PairLaw fixedSet σ := by
  obtain ⟨ω,hw⟩ := (four_fit hs hu).margin
  refine ⟨ω,hw.pos,?_⟩
  intro α ha s ht
  have h := fixed_pass hb hv ha
  obtain ⟨f,hf,_,rfl⟩ := ha
  exact h.irrational_pair (by norm_num) hw
    (denominators hf (fun n => show 4 ≤ n+4 by omega)) ht

/-- C04, construction theorem. Digits are numbered from zero in Lean. -/
theorem construct (hb : BiasBound) (hv : VarBound) (hend : EndBound) (b : Ceiling) :
    dimH (fullSet b) = 1 ∧
    value (selected b.law (fullData b)) ∈ fullSet b ∧
    (∀ α ∈ fullSet b, HasDigits b.B α ∧ ExponentTwo α) ∧
    Uniform (fullSet b) ∧
    ∀ σ : ℝ, 0 < σ → σ < 2 → PairLaw (fullSet b) σ := by
  refine ⟨full_dimension b,selected_mem (full_priced b),?_,?_,fun _ => unrestricted_pair hb hv b⟩
  · rintro _ ⟨f,hf,_,rfl⟩
    refine ⟨⟨f,?_,rfl⟩,exponent_two hf (fun _ => min_le_right _ _)⟩
    intro n
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hf n)
    exact mem_Icc.mpr ⟨hl,hu.trans (min_le_left _ _)⟩
  · apply uniform hend
    intro k
    exact ⟨1/((k:ℝ)+4),by positivity,fun _ ha => full_pass hb hv k ha⟩

/-- C04, fixed-alphabet corollary, including the endpoint σ = 5/4. -/
theorem four (hb : BiasBound) (hv : VarBound) :
    ENNReal.ofReal 0.78 ≤ dimH fixedSet ∧
    value (selected Four.law fixedData) ∈ fixedSet ∧
    (∀ α ∈ fixedSet, HasDigits (fun _ => 4) α ∧ ExponentTwo α) ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ 5/4 → PairLaw fixedSet σ := by
  refine ⟨fixed_dimension,selected_mem fixed_priced,?_,fun _ => restricted_pair hb hv⟩
  rintro _ ⟨f,hf,_,rfl⟩
  exact ⟨⟨f,hf,rfl⟩,exponent_two hf (fun n => show 4 ≤ n+4 by omega)⟩

end BeyondBox.ApproxPath
