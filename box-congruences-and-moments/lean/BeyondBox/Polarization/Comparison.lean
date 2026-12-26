module

public import BeyondBox.Polarization.Restriction

/-!
# The comparison for all digit directions

The geometric inputs consist of restriction for normalized ample classes,
reduction of those curves, and the marked Hom data. The output is a test
on subspaces already defined over the fixed field.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module
open scoped Classical

namespace BeyondBox.Polarization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {a : V →ₗ[ℝ] ℝ} {τ ε x : ℝ} {A B : V}

open Slope

variable {F I : Type*} [Field F] [Fintype I] {G : Set (F ≃+* F)} {P : Models V}

open Contact

variable {J : Type*} [Fintype J] {n : J → ℕ} {r : ℕ} {μ : J → ℝ} {z : ℝ}
  {E : ∀ j, Bundle P G (Fin (n j))}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Finset (ι → ℕ)}
  {b : ι → J} {θ : J → ℝ} {δ : ℝ} {K N : ℕ} {ρ : ℚ} {L : V}

/-- Mehta–Ramanathan restriction on a common very ample multiple,
followed by spreading out the curve and its maps. -/
def Restriction (E : ∀ j, Bundle P G (Fin (n j))) (L : V)
    (Λ : Finset (ι → ℕ)) (b : ι → J) (θ : J → ℝ) (K N r : ℕ) (δ : ℝ) :=
  ∀ A ∈ P.normalized, ∃ z : ℝ, 0 < z ∧ ∃ μ : J → ℝ, Realizes E A z μ ∧
    Spread Λ b θ K N r n δ (z * P.power A L) μ

theorem comparison (H : Restriction E L Λ b θ K N r δ)
    (C : Parameters Λ b θ K N ρ δ) (ha : P.Positive a)
    (hl : ∃ X ∈ P.nef, ∃ Y ∈ P.nef, L = X-Y)
    (hi : ∀ j, (E j).Invariant a) (hf : ∀ j, (E j).Test a) :
    0 ≤ a L := by
  by_contra! hn
  obtain ⟨Z,hz,h⟩ := negative ha hn hl hi hf r
  obtain ⟨z,hz',ν,hν,hS⟩ := H Z hz
  exact (h z hz' ν hν).not_ge (hS.curve C)

/-- Fixed geometry independent of the subsequence used to take a height limit. -/
structure System (Λ : Finset (ι → ℕ)) (b : ι → J) (θ : J → ℝ)
    (K N r : ℕ) (n : J → ℕ) (δ : ℝ) where
  Class : Type
  [add : AddCommGroup Class]
  [moduleV : Module ℝ Class]
  models : Models Class
  FieldOver : Type
  [field : Field FieldOver]
  symmetries : Set (FieldOver ≃+* FieldOver)
  bundle : ∀ j, Bundle models symmetries (Fin (n j))
  main : Class
  difference : ∃ X ∈ models.nef, ∃ Y ∈ models.nef, main = X-Y
  curves : Restriction bundle main Λ b θ K N r δ

attribute [instance] System.add System.moduleV System.field

variable (Y : System Λ b θ K N r n δ)

theorem System.nonnegative (C : Parameters Λ b θ K N ρ δ)
    (f : Y.Class →ₗ[ℝ] ℝ) (h : Y.models.Positive f)
    (hi : ∀ j, (Y.bundle j).Invariant f) (hf : ∀ j, (Y.bundle j).Test f) :
    0 ≤ f Y.main := comparison Y.curves C h Y.difference hi hf

end BeyondBox.Polarization
