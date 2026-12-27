module

public import BeyondBox.TwistEuler.Degree
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Dedekind zeta inputs and residues
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {S : Finset ℕ}

open Filter NumberField
open scoped Topology

/-- For the linear factors take the rationals. For each other factor
take the field obtained by adjoining a root. The two arithmetic inputs
are the degree-one count from Dedekind--Kummer off the discriminant and
the ordinary Euler product of the Dedekind zeta function in the half
plane of absolute convergence. A zero slot pads the residue-degree list. -/
structure Dedekind (r : ℕ → Fin (n+1) → ℕ) (S : Finset ℕ) where
  K : Fin (n+1) → Type
  [fieldK : ∀ i, Field (K i)]
  [numberK : ∀ i, NumberField (K i)]
  degree : Fin (n+1) → ℕ → Fin 4 → ℕ
  degreeOne : ∀ i p, p.Prime → p ∉ S →
    (univ.filter fun j => degree i p j = 1).card = r p i
  euler : ∀ i t, 0 < t → HasProd (fun p => Z (degree i) p t)
    (dedekindZeta (K i) (↑(1+t:ℝ))).re

theorem pole_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ => t * (dedekindZeta K (↑(1+t:ℝ))).re)
      (𝓝[>] 0) (𝓝 (dedekindZeta_residue K)) := by
  have hu : Tendsto (fun t : ℝ => 1+t) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : (0:ℝ) < t)
      exact lt_add_of_pos_right _ ht
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hu)
  simpa [Function.comp_def,Complex.mul_re] using ht

attribute [local instance] Dedekind.fieldK Dedekind.numberK

def Dedekind.data (D : Dedekind r S) : PoleData r S where
  degree := D.degree
  degreeOne := D.degreeOne
  z i t := (dedekindZeta (D.K i) (↑(1+t:ℝ))).re
  residue i := dedekindZeta_residue (D.K i)
  posRes i := dedekindZeta_residue_pos (D.K i)
  pole i := pole_limit (D.K i)
  euler := D.euler

end BeyondBox.TwistEuler
