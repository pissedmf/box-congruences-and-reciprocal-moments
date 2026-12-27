module

public import BeyondBox.RadicalBound.Density
public import BoxMoments.Birational.Chart

/-!
# Pulling back exceptions through a fixed birational chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open BoxMoments.Geometry

variable {A Ω : Type*} {s : ℕ} {Y : FixedPair}

/-- On the chosen inverse chart the pullback of every proper closed set
is avoided by imposing the nonvanishing of one rational polynomial.
Use the generic-point construction from Box Moments with rational
evaluation, allowing arbitrary denominators at individual arguments. -/
theorem avoid_closed (U : BoxMoments.Birational.Chart Y (MvPolynomial (Fin s) ℚ))
    (Z : Set Y.X) (hz : IsClosed Z) (hp : Z ≠ Set.univ) :
    ∃ P : MvPolynomial (Fin s) ℚ, P ≠ 0 ∧ ∀ t : Fin s → ℚ, MvPolynomial.eval t P ≠ 0 →
      ∃ h : MvPolynomial.eval t U.d ≠ 0, Y.point (U.point ⟨MvPolynomial.eval t, h⟩) ∉ Z := by
  have ho := (Y.eventually_iff (fun y => Y.point y ∉ Z)).mpr ⟨Z, hz, hp, fun _ h => h⟩
  obtain ⟨P, hP, h⟩ := U.generic ho
  exact ⟨P, hP, fun t ht => h (MvPolynomial.eval t) ht⟩

/-- The same argument in one variable, now counting exceptional arguments
even if several representatives have the same affine coordinate. -/
theorem finite_exception (c : Chart A)
    (U : BoxMoments.Birational.Chart Y (MvPolynomial (Fin 1) ℚ))
    (point : A → InteriorPoint Y.π Y.D)
    (identifies : ∀ x (h : MvPolynomial.eval (fun _ : Fin 1 => c.coordinate x) U.d ≠ 0),
      point x = U.point ⟨MvPolynomial.eval (fun _ : Fin 1 => c.coordinate x), h⟩)
    (Z : Set Y.X) (hz : IsClosed Z) (hp : Z ≠ Set.univ) :
    ∃ E : Finset A, ∀ x, x ∉ E → Y.point (point x) ∉ Z := by
  obtain ⟨P, hP, h⟩ := avoid_closed U Z hz hp
  let E : Set A := {x | Y.point (point x) ∈ Z}
  have hE : E.Finite := by
    apply finite_of_card_bound (B := ((c.mult * P.totalDegree : ℕ) : ℝ))
    intro S hS
    suffices S.card ≤ c.mult * P.totalDegree by exact_mod_cast this
    by_contra! hs
    obtain ⟨t, ht, hg⟩ := c.grid P hP S hs
    have he : c.coordinate ∘ t = (fun _ : Fin 1 => c.coordinate (t 0)) := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [he] at hg
    obtain ⟨h₀, h₁⟩ := h _ hg
    have hb : Y.point (point (t 0)) ∈ Z := hS _ (ht 0)
    rw [identifies _ h₀] at hb
    exact h₁ hb
  exact ⟨hE.toFinset, fun x hx he => hx (hE.mem_toFinset.mpr he)⟩

/-- Fixed parametrizations that cover the chosen inverse chart also lift
tuples away from any later exceptional set. -/
theorem lift_exception (c : A → ℚ)
    (U : BoxMoments.Birational.Chart Y (MvPolynomial (Fin s) ℚ))
    (x : Ω → Fin s → A) (point : Ω → InteriorPoint Y.π Y.D)
    (realize : ∀ t (h : MvPolynomial.eval (c ∘ t) U.d ≠ 0), ∃ z : Ω,
      x z = t ∧ point z = U.point ⟨MvPolynomial.eval (c ∘ t), h⟩)
    (Z : Set Y.X) (hz : IsClosed Z) (hp : Z ≠ Set.univ) :
    ∃ P : MvPolynomial (Fin s) ℚ, P ≠ 0 ∧ ∀ t : Fin s → A,
      MvPolynomial.eval (c ∘ t) P ≠ 0 → ∃ z : Ω, x z = t ∧ Y.point (point z) ∉ Z := by
  obtain ⟨P, hP, h⟩ := avoid_closed U Z hz hp
  refine ⟨P, hP, fun t ht => ?_⟩
  obtain ⟨h₀, h₁⟩ := h _ ht
  obtain ⟨z, hx, he⟩ := realize t h₀
  exact ⟨z, hx, by rw [he]; exact h₁⟩

end BeyondBox.RadicalBound
