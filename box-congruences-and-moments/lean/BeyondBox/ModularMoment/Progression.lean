module

public import BeyondBox.ModularMoment.Example
public import BeyondBox.Sparse.Progressions
public import BeyondBox.Geometry.Converse

/-!
# Moment estimates on finite progressions of arbitrary gaps
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} {k : Fin t → ℕ}
    {ε L L₂ L₃ C₀ : ℝ}

theorem modular_progression {p : ℕ} [Fact p.Prime]
    (H : Estimate k (fun _ _ => True) ε (2^Fintype.card ι) L)
    (h : Widths ι) (a : (ι → ℤ) →+ ZMod p) (b : ZMod p) :
    let A := h.grid.image (fun x => a x + b)
    ∀ (w : A → ℂ) (s : ℕ), moment k (fun x : A => (x:ZMod p)) w s ≤
      L * (A.card:ℝ)^ε * loss k A.card p *
      (A.card:ℝ)^(s - ∑ j, k j) * mass univ w ^ s := by
  intro A w s
  refine H p A (h.grid_nonempty.image _) ?_ trivial w s
  exact_mod_cast image_doubling h a b

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

theorem quadratic_example (V : MappingIncidences R)
    (H : Estimate quadratic (short quadratic) ε C₀ L₂)
    (A : Finset R) (ha : A.Nonempty) (hd : ((A+A).card:ℝ) ≤ C₀ * A.card) :
    A.card^3 ≤ (solutions quadratic A 3).card ∧
    ((solutions quadratic A 3).card:ℝ) ≤ L₂ * (A.card:ℝ)^ε * (A.card:ℝ)^3 := by
  simpa only [degree_two, Nat.sub_self, pow_zero, mul_one] using
    solution_count V H A ha hd 3

/-- No properness of the digit map is needed. Counts depend on the image size. -/
theorem progression_examples (V : MappingIncidences R)
    (H₂ : Estimate quadratic (short quadratic) ε (2^Fintype.card ι) L₂)
    (H₃ : Estimate sparse (short sparse) ε (2^Fintype.card ι) L₃)
    (h : Widths ι) (a : (ι → ℤ) →+ R) (b : R) :
    let A := h.grid.image (fun x => a x + b)
    (A.card^3 ≤ (solutions quadratic A 3).card ∧
      ((solutions quadratic A 3).card:ℝ) ≤ L₂ * (A.card:ℝ)^ε * (A.card:ℝ)^3) ∧
    (A.card^11 ≤ (solutions sparse A 11).card ∧
      ((solutions sparse A 11).card:ℝ) ≤ L₃ * (A.card:ℝ)^ε * (A.card:ℝ)^11) := by
  intro A
  have ha : A.Nonempty := h.grid_nonempty.image _
  have hd : ((A+A).card:ℝ) ≤ 2^Fintype.card ι * A.card := by
    exact_mod_cast image_doubling h a b
  exact ⟨quadratic_example V H₂ A ha hd, sparse_example V H₃ A ha hd⟩

end BeyondBox.ModularMoment
