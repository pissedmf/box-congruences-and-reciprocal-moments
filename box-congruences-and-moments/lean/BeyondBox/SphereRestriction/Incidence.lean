module

public import BeyondBox.SphereRestriction.Sections

/-!
# Principalized incidence under normalization of projective coordinates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

variable {R : Type*} [CommRing R] {b n e : ℕ}

/-- A projective chart at a general point of a prime, before normalization.
The scalar used to normalize the tuple is shared by all sites, and there is
a single independent unit for the coefficient representative. -/
structure LocalIncidence (b : ℕ) (s : R) (e : ℕ) (sites : Finset (Fin n))
    (anchor : Fin n) (p : Fin n → R) where
  x : Fin n → Fin 3 → R
  w : Fin (coeffDim b) → R
  r : Rˣ
  v : Rˣ
  sphere : ∀ i ∈ sites, ∑ j, (↑r * x i j) ^ 2 = 1
  measured : ∀ i ∈ sites,
    p i = localValue (fun j => ↑v * w j) (fun k => ↑r * x i k)
  order : ∀ i ∈ sites, i ≠ anchor →
    s^e ∣ localValue w (x i) - localValue w (x anchor)

namespace LocalIncidence

variable {s : R} {sites : Finset (Fin n)} {anchor : Fin n} {p : Fin n → R}
  (D : LocalIncidence b s e sites anchor p)

theorem difference (ha : anchor ∈ sites) (i : Fin n) (hi : i ∈ sites) :
    p i - p anchor = (↑D.v * (↑D.r)^b) *
      (localValue D.w (D.x i) - localValue D.w (D.x anchor)) := by
  rw [D.measured i hi, D.measured anchor ha, localValue_scale, localValue_scale, mul_sub]

include D in
theorem principal (ha : anchor ∈ sites) (i : Fin n) (hi : i ∈ sites) (hne : i ≠ anchor) :
    ∃ g, p i - p anchor = s^e * g := by
  obtain ⟨g,hg⟩ := D.order i hi hne
  refine ⟨↑D.v * (↑D.r)^b * g, ?_⟩
  rw [D.difference ha i hi, hg]
  ring

end LocalIncidence

end BeyondBox.SphereRestriction
