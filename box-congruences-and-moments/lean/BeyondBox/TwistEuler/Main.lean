module

public import BeyondBox.TwistEuler.Global
public import BeyondBox.TwistEuler.Series
public import BeyondBox.TwistEuler.Dedekind
public import BeyondBox.TwistEuler.Selection

/-!
# The cubic Euler products and both profile laws
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ} {p : ℕ}

open BeyondBox.TwistDirections

namespace PoleData

variable (D : PoleData r S) (R) (e : Bool)

/-- The residue is the positive regular product times the field residues. -/
def constant (ν : ℝ) := D.regular R e ν 0 * ∏ i, D.residue i

variable {R}

def factorization (h : Bounds r R S) (ν : ℝ) (hν : ν < 1) :
    Factorization mi (tilt m0 ν (weights r R S e)) (D.constant R e ν) where
  B := D.regular R e ν
  z := D.z
  residue := D.residue
  positive := D.regular_pos e ν h _
  posRes := D.posRes
  regular := (D.continuous_regular e ν h).continuousAt
  pole := D.pole
  series s hs := by
    rw [regular,mul_assoc]
    exact h.series_of_product e ν s hν hs (D.product e ν h s hs)
  constant_eq := rfl

def weight (h : Bounds r R S) :
    Weight mi m0 (weights r R S e) (D.constant R e 0) where
  nonneg := h.weights_nonneg e
  base := by
    have ht : tilt m0 0 (weights r R S e) = weights r R S e := by
      funext q
      simp [tilt]
    exact ht ▸ D.factorization e h 0 zero_lt_one
  ν := 1/2
  hν := by norm_num
  C' := D.constant R e (1/2)
  tilted := D.factorization e h (1/2) (by norm_num)

end PoleData

/-- Both weights use every genuine assignment and the same finite region
selector. The exact weight uses local differences and the majorant uses
the unrestricted root counts. -/
def profiles (h : Bounds r R S) (K : Dedekind r S) :
    Profiles (n+1) (P n S) where
  good := mi
  bad := m0
  pos := mi_pos
  badpos := m0_pos
  a := a r R
  b := b r R
  ca := K.data.constant R true 0
  cb := K.data.constant R false 0
  main := K.data.weight true h
  major := K.data.weight false h
  select := select S
  mem := mem_select S

end BeyondBox.TwistEuler
