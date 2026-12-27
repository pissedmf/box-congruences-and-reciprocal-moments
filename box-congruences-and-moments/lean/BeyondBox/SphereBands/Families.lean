module

public import BeyondBox.SphereBands.Statement

/-!
# Normalized measurements and coefficient margins
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

abbrev Measurement (d M : ℕ) := ℝ → (Fin d → ℤ) → (Fin M → ℝ)
abbrev Normals (k M : ℕ) := Fin k → Fin M → ℝ
abbrev Parameters (k M : ℕ) := Fin k × Fin M → ℤ

variable {d k M : ℕ}

def OnSphere (R : ℝ) (x : Fin d → ℤ) : Prop := (∑ i, (x i : ℝ)^2) = R^2

def Measured (m : Measurement d M) (R : ℝ) (v : Fin M → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ i, v i * m R x i

/-- In the polynomial application the coordinates are degree-b monomials
divided by R^(b-1). -/
def BoundedMeasurement (m : Measurement d M) : Prop :=
  ∀ R, 1 ≤ R → ∀ x, OnSphere R x → ∀ i, |m R x i| ≤ R

def FullMeasurement (d M : ℕ) (m : Measurement d M) (S : Set (Fin M → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ (R H a : ℝ) (v : Fin M → ℝ) (A : Finset (Fin d → ℤ)),
    2 ≤ R → 0 ≤ H → v ∈ S →
    (∀ x ∈ A, (∑ i, (x i : ℝ)^2) = R^2 ∧
      |(∑ i, v i * m R x i) - a| ≤ H) →
    (A.card : ℝ) ≤ C * (1 + H) * R ^ ε

def Margin (S T : Set (Normals k M)) : Prop :=
  ∃ η B : ℝ, 0 < η ∧ 1 ≤ B ∧ ∀ c ∈ S, (∀ j i, |c j i| ≤ B) ∧
    ∀ c' : Normals k M, (∀ j i, |c' j i - c j i| ≤ η) →
      c' ∈ T ∧ ∀ j, ∃ i, η ≤ |c' j i|

def single (S : Set (Fin M → ℝ)) : Set (Normals 1 M) := {v | v 0 ∈ S}

def scaled (w : Parameters k M) (s : ℝ) : Normals k M :=
  fun j i => (w (j, i) : ℝ) / s

def Common (R : ℝ) {t : ℕ} (X : Fin t → Fin d → ℤ) : Prop :=
  ∀ i, OnSphere R (X i)

/-- The maximum projected difference condition. The lower normalization
L need only be a lower bound on the norm of every integer coefficient block. -/
def Agreement (m : Measurement d M) {t : ℕ} (R : ℝ) (X : Fin t → Fin d → ℤ)
    (w : Parameters k M) (L Δ : ℝ) : Prop :=
  ∀ (p q : Fin t) (j : Fin k),
    |Measured m R (fun i => (w (j,i) : ℝ)) (X p) -
      Measured m R (fun i => (w (j,i) : ℝ)) (X q)| ≤ Δ * L * R

/-- Conditions enabling evaluation in a fixed real chart family. -/
structure Admissible (T : Set (Normals k M)) (w : Parameters k M) (L U : ℝ) : Prop where
  domain : ∃ s : ℝ, 0 < s ∧ scaled w s ∈ T
  lower : ∀ j, ∃ i, L ≤ |(w (j,i) : ℝ)|
  upper : ∀ j i, |(w (j,i) : ℝ)| ≤ U
  positive : 0 < L
  height : 1 ≤ U

def Narrow (m : Measurement d M) (R δ : ℝ) (v : Normals k M) (a : Fin k → ℝ)
    (A : Finset (Fin d → ℤ)) : Prop :=
  ∀ x ∈ A, OnSphere R x ∧ ∀ j, |Measured m R (v j) x - a j| ≤ R ^ (-δ)

end BeyondBox.SphereBands
