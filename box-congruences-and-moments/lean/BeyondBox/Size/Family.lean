module

public import BeyondBox.Size.Variations

/-!
# Parametrization from local contact and independent first variations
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

structure Samples (V : Window U) where
  X : U.Ring
  Y : U.Ring
  fixed : ∀ i, Set (U.F i)
  r : ι → ℕ
  first : ∀ᶠ i in U.l, U.read i X ∈ V.S 1 i
  second : ∀ᶠ i in U.l, U.read i Y ∈ V.S 1 i
  independent : ∀ i, Indep (U.D i) (V.A i) (U.read i X) (V.z i) (fixed i) (r i)
  contact : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in U.l, (U.D i).high (V.z i) 0 ∧
    ∀ B C, Allowed (U.D i) (V.A i) (V.z i) (fixed i) B →
      Allowed (U.D i) (V.A i) (V.z i) (fixed i) C →
      Site (U.D i) (V.z i) (B (U.read i X)) (B (U.read i Y))
        (C (U.read i X)) (C (U.read i Y)) δ

namespace Samples

variable (S : Samples V)

def table : Table V where
  r := S.r
  rows i := (Size.rows (S.independent i)).choose

def data : Local S.table where
  X := S.X
  Y := S.Y
  fixed := S.fixed
  first := S.first
  second := S.second
  rows i := (Size.rows (S.independent i)).choose_spec
  contact := S.contact

variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E] (φ : U.Limit →+* E)

theorem path {C : ℕ} (hg : U.Growing)
    (hc : ∀ᶠ i in U.l, 0 < S.r i ∧ V.l i + V.u i ≤ S.r i*C) (hr : Family.Projection E) :
    ∃ (P : MvPolynomial (Fin 2) U.Limit) (p : Fin 2 → E[X]),
      P ≠ 0 ∧ relations S.data.direction (2*(4*C+3)) P ∧ (∀ e, V.Ratio (P.coeff e)) ∧
      0 < (p 0).natDegree ∧ (p 0).eval 0 = φ (U.take S.X) ∧ (p 1).eval 0 = φ (U.take S.Y) ∧
      MvPolynomial.aeval p (P.map φ) = 0 := by
  obtain ⟨P,p,hP,hR,hc',hp,hz,he⟩ := S.data.curve φ hg (C := C) hc hr
  exact ⟨P,p,hP,hR,hc',hp,hz 0,hz 1,he⟩

end Samples

end BeyondBox.Size
