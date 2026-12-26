module

public import BeyondBox.Size.Bands

/-!
# Polynomial parametrization from undifferentiated contact equations
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

open Jet

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _

local instance (i : ι) : Module ℤ (U.F i) := AddCommGroup.toIntModule _

open Eliminant

structure Source (V : Window U) where
  S : ∀ i, Set (U.F i)
  root : U.Terms
  ground : ∀ i, root i ∈ V.A i
  Q : ∀ i, Equation (U.D i) (V.A i) (V.z i) (insert (root i) (S i))
  r : ι → ℕ
  independent : ∀ i, Indep (U.D i) (V.A i) ((Q i).point 0) (V.z i) (S i) (r i+1)
  moderate : ∀ j, (fun i => (Q i).point j) ∈ U.moderate
  fits : ∀ᶠ i in U.l, (Q i).fits (V.l i) (V.u i)
  contact : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in U.l, (U.D i).high (V.z i) 0 ∧ (Q i).contact δ

namespace Source

variable (B : Source V)

def coordinate (j : Fin 2) : U.Ring := ⟨fun i => (B.Q i).point j,B.moderate j⟩

def samples : Samples V where
  X := B.coordinate 0
  Y := B.coordinate 1
  fixed i := insert (B.root i) (B.S i)
  r := B.r
  first := B.fits.mono fun i hi => (B.Q i).short hi (V.nz i) 0
  second := B.fits.mono fun i hi => (B.Q i).short hi (V.nz i) 1
  independent i := (B.independent i).fix (B.ground i)
  contact := by
    obtain ⟨δ,hδ,he⟩ := B.contact
    refine ⟨δ,hδ,?_⟩
    filter_upwards [he] with i hi
    exact ⟨hi.1,fun _ _ h g => (B.Q i).site hi.2 h g⟩

abbrev direction := B.samples.data.direction

variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E] (φ : U.Limit →+* E)

theorem curve {C : ℕ} (hg : U.Growing)
    (hc : ∀ᶠ i in U.l, 0 < B.r i ∧ V.l i + V.u i ≤ B.r i*C) (hr : Family.Projection E) :
    ∃ (P : MvPolynomial (Fin 2) U.Limit) (p : Fin 2 → E[X]),
      P ≠ 0 ∧ relations B.direction (2*(4*C+3)) P ∧ (∀ e, V.Ratio (P.coeff e)) ∧
      0 < (p 0).natDegree ∧ (p 0).eval 0 = φ (U.take (B.coordinate 0)) ∧
      (p 1).eval 0 = φ (U.take (B.coordinate 1)) ∧ MvPolynomial.aeval p (P.map φ) = 0 :=
  B.samples.path φ hg (C := C) hc hr

end Source

end BeyondBox.Size
