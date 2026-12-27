module

public import BeyondBox.SpecializationFields.Cross
public import BeyondBox.SpecializationFields.Regular
public import BeyondBox.SpecializationFields.Unmarked
public import BeyondBox.SpecializationFields.Simultaneous
public import BeyondBox.SpecializationFields.Sextic

/-!
# Specialization fields, multiplicities and the density question
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry BeyondBox.BranchFactors BeyondBox.FieldParameters
open scoped Classical Topology

namespace BeyondBox.SpecializationFields

open SplitForm

variable {τ κ ν X ι Γ K : Type*} [Fintype ι] [Field K] [CharZero K]
    [Group Γ] [Fintype Γ] [MulAction Γ τ] {m B : ℕ} {pairs : Datum → Prop}
    {f : τ → κ} {d : κ → ℕ} {A : Reduced τ} {F : SplitForm K A.r}
    {A₀ : PrimitiveChart F A.h A.F} {Z : Cover A ι m B} {N : Counted f d B}
    {P : Parameters τ ν} {L : Local X} {G : Region (2 * (m : ℝ) / B)}

/-- Representatives for the base symmetries, with no multiplicity from lifts. -/
structure BaseAction (Γ : Type*) [Group Γ] [MulAction Γ τ]
    (A₀ : PrimitiveChart F A.h A.F) (f : τ → κ) where
  mat : Γ → Transform K
  branch : ∀ γ, F.Matches F (mat γ)
  effect : ∀ γ δ, (∀ z, wedge (mat γ z) (mat δ z) = 0) → γ = δ
  identity : mat 1 = LinearEquiv.refl K (Plane K)
  act : ∀ γ x, wedge (mat γ (A₀.pt x)) (A₀.pt (γ • x)) = 0
  invariant : ∀ (γ : Γ) x, f (γ • x) = f x

omit [CharZero K] [Fintype Γ] in
theorem BaseAction.symmetry (U : BaseAction Γ A₀ f) : Symmetry Γ f := by
  apply symmetry_of_linear A₀ f U.mat U.act _ U.invariant
  intro γ h
  apply U.effect
  rw [U.identity]
  exact h

/-- Conditional D03 field count. The external geometric, local, height,
lattice, thin-set and uniform surface inputs are explicit data. -/
theorem specialization_theorem (D : SieveData Z N P L G)
    (hv : Truncated pairs) (M : Models pairs A)
    (models : ∀ s, PowerModel pairs A Z.bad.primeFactors s)
    (hb : HeathBrown F F) (E : RationalSchemes A₀ A₀ f f (sameOrbit Γ))
    (U : BaseAction Γ A₀ f) :
    Fintype.card Γ ≤ A.r.factorial ∧
      0 < G.V / (2 * (Fintype.card Γ : ℝ)) * L.eulerI ∧
      Conclusions Γ N.points f G.V L.eulerI (2 / B) ((2 - saving m B) / B) := by
  have hr : 3 ≤ A.r := by rw [Z.degree]; exact Z.branch.three_le
  exact ⟨graph_count U.mat hr U.branch U.effect,
    (distinct_specialization_fields D hv M hb (E.toIsom hr) U.symmetry).1,
    specialization_moments D hv M hb (E.toIsom hr) U.symmetry models⟩

/-- The specialization proportion. The denominator counts all G-fields by
their own absolute discriminants, as in König--Legrand Question 1.1. -/
theorem specialization_density {V I rate : ℝ}
    (h : Conclusions Γ N.points f V I (2 / B) ((2 - saving m B) / B))
    (hc : 0 < V / (2 * (Fintype.card Γ : ℝ)) * I)
    (hg : 2 * m < B) (all : ℝ → ℝ) (hl : BeyondBox.SpecializationFields.Lower all rate)
    (hr : 2 / (B : ℝ) < rate) :
    Upper (fun X => (N.fields X).card / all X) (-(rate - 2 / B)) ∧
      Tendsto (fun X => (N.fields X).card / all X) atTop (𝓝 0) := by
  have he : (2 - saving m B) / B ≤ 2 / (B : ℝ) :=
    div_le_div_of_nonneg_right (sub_le_self _ (saving_pos hg).le) (Nat.cast_nonneg _)
  exact proportion (S := N.fields) hc.le h.fields he hl hr

theorem main_exponent {g : ℕ} (hm : 2 ≤ m) (hg : 2 ≤ g)
    (hB : B = 2 * m + 2 * g - 2) :
    2 / (B : ℝ) = 1 / ((m : ℝ) + g - 1) ∧ 2 / (B : ℝ) < 1 / (m : ℝ) := by
  have hb : 2 * m < B := by omega
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB' : 2 * (m : ℝ) < B := by exact_mod_cast hb
  have he : (B : ℝ) = 2 * (m : ℝ) + 2 * g - 2 := by
    rw [hB,Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hz : 0 < (m : ℝ) + g - 1 := by linarith
  have hp : (0 : ℝ) < B := by linarith
  exact ⟨(div_eq_div_iff hp.ne' hz.ne').mpr (by linarith),strict_threshold hm' hB'⟩

end BeyondBox.SpecializationFields
