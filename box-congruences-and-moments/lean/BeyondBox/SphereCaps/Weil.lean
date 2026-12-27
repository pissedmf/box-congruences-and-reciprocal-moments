module

public import BoxMoments.Geometry.Height
public import Mathlib.Tactic.LinearCombination

/-!
# Weil representatives for divisor classes on a fixed model
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.SphereCaps

/-- The elementary part of the Weil height machine used below.
A class admits many representatives. A generically lower bounded
representative can be shifted by a constant to one which is nonnegative. -/
structure HeightGroup (Y : Datum) where
  Cl : Type
  [group : AddCommGroup Cl]
  represents : Cl → (Y.Point → ℝ) → Prop
  effective : Cl → Prop
  exists_height : ∀ L, ∃ f, represents L f
  effective_height : ∀ L, effective L → ∃ f, represents L f ∧ ∀ᶠ y in Y.generic, 0 ≤ f y
  bounded : ∀ {L f g}, represents L f → represents L g →
    ∃ B : ℝ, ∀ᶠ y in Y.generic, f y - B ≤ g y
  zero : represents 0 (fun _ => 0)
  add : ∀ {L M f g}, represents L f → represents M g →
    represents (L + M) (fun y => f y + g y)
  integer : ∀ {L f}, represents L f → ∀ n : ℤ,
    represents (n • L) (fun y => (n : ℝ) * f y)

attribute [instance] HeightGroup.group

namespace HeightGroup

variable {Y : Datum} (H : HeightGroup Y)

theorem sum {ι : Type} (s : Finset ι) (a : ι → ℤ) (L : ι → H.Cl)
    (f : ι → Y.Point → ℝ) (hf : ∀ i, H.represents (L i) (f i)) :
    H.represents (∑ i ∈ s, a i • L i) (fun y => ∑ i ∈ s, (a i : ℝ) * f i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using H.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact H.add (H.integer (hf i) (a i)) ih

theorem moving_part {A B E : H.Cl} {f g h : Y.Point → ℝ}
    (hA : H.represents A f) (hB : H.represents B g) (hE : H.represents E h)
    (he : A = B + E) : ∃ C : ℝ, ∀ᶠ y in Y.generic, f y - g y - C ≤ h y := by
  rw [he] at hA
  obtain ⟨C,hc⟩ := H.bounded hA (H.add hB hE)
  refine ⟨C,?_⟩
  filter_upwards [hc] with y hy
  linarith only [hy]

/-- The lower bound for a divisor decomposition uses only representatives
of individual prime divisors, combined after the classes are identified. -/
theorem decomposition {A E K : H.Cl} {f g : Y.Point → ℝ} (a b : ℤ)
    (hA : H.represents A f) (hE : H.represents E g) (hK : H.represents K Y.canonical)
    {n : ℕ} (z : Fin n → ℤ) (F : Fin n → H.Cl)
    (hf : ∀ i, H.effective (F i)) (he : K = a • A + b • E + ∑ i, z i • F i) :
    ∃ (p : Y.Point → Fin n → ℝ) (B : ℝ), ∀ᶠ y in Y.generic, (∀ i, 0 ≤ p y i) ∧
      (a : ℝ) * f y + (b : ℝ) * g y + (∑ i, (z i : ℝ) * p y i) - B ≤ Y.canonical y := by
  choose u hu hp using fun i => H.effective_height _ (hf i)
  rw [he] at hK
  have h := H.add (H.add (H.integer hA a) (H.integer hE b)) (H.sum univ z F u hu)
  obtain ⟨B,hb⟩ := H.bounded h hK
  exact ⟨fun y i => u i y,B,(eventually_all.mpr hp).and hb⟩

end HeightGroup

end BeyondBox.SphereCaps
