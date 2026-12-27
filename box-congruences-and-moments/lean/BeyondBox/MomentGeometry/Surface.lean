module

public import BeyondBox.MomentGeometry.Dimension
public import BeyondBox.Polarization.Comparison

/-!
# Passing the weighted contact correction through the restriction comparison
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Polarization BeyondBox.MomentGeometry.Contact
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Finset (ι → ℕ)}
  {d : Λ → ℕ} {θ v : ℝ} {K N R r : ℕ} {s : ℚ}

/-- As in the sparse base case the numerical class can be any
difference of nef classes. The marked curves now use equation-dependent
supports and carry the changed coefficient in the main class. -/
structure ComparisonClass {Λ : Finset (ι → ℕ)} (d : Λ → ℕ) (θ v : ℝ) (K N R r : ℕ) where
  Class : Type
  [add : AddCommGroup Class]
  [moduleV : Module ℝ Class]
  models : Polarization.Models Class
  FieldOver : Type
  [field : Field FieldOver]
  symmetries : Set (FieldOver ≃+* FieldOver)
  bundle : ∀ _ : ι, Bundle models symmetries (Fin (r+1))
  main : Class
  difference : ∃ X ∈ models.nef, ∃ Y ∈ models.nef, main = X-Y
  curves : ∀ A ∈ models.normalized,
    ∃ z : ℝ, 0 < z ∧ ∃ μ : ι → ℝ, Realizes (n := fun _ => r+1) bundle A z μ ∧
      Spread d θ v K N R (fun _ => r+1) (Cluster.rate K) (z * models.power A main) μ

attribute [instance] ComparisonClass.add ComparisonClass.moduleV ComparisonClass.field

theorem ComparisonClass.nonnegative (Y : ComparisonClass d θ v K N R r)
    (hr : Rates θ s v) (P : Buffer Λ K N θ s v)
    (f : Y.Class →ₗ[ℝ] ℝ) (hf : Y.models.Positive f)
    (hi : ∀ j, (Y.bundle j).Invariant f) (ht : ∀ j, (Y.bundle j).Test f) :
    0 ≤ f Y.main := by
  by_contra! h
  obtain ⟨Z,hz,hz'⟩ := Polarization.negative (n := fun _ : ι => r+1)
    (E := Y.bundle) hf h Y.difference hi ht R
  obtain ⟨z,hz₀,μ,hμ,hS⟩ := Y.curves Z hz
  exact (hz' z hz₀ μ hμ).not_ge (hS.curve hr P le_rfl)

theorem loss_nonneg (ι : Type) [Fintype ι] {J : Type} [Fintype J]
    (d : J → ℕ) (θ : ℝ) (hk : 0 < K) : 0 ≤ loss ι d θ (Cluster.rate K) := by
  exact add_nonneg (sum_nonneg fun _ _ => le_max_left _ _)
    (mul_nonneg (Nat.cast_nonneg _) (Cluster.rate_pos hk).le)

end BeyondBox.MomentGeometry.Arithmetic
