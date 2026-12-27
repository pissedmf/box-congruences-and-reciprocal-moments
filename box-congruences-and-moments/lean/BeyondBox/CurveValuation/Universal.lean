module

public import BeyondBox.CurveValuation.Height
public import BeyondBox.FibreFamily.Visible
public import BeyondBox.FibreFamily.Flip
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# A finite universal coefficient ring for the moving point and equation
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Jet BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}

local instance moduleIntUniversal : Module ℤ U.Limit := AddCommGroup.toIntModule _

namespace Geometric

variable (H : FibreFamily.Sequence U d N γ)

abbrev Variables (d : ℕ) := Fin 2 ⊕ ↥(shape d)
abbrev Parameters (d : ℕ) := MvPolynomial (Variables d) ℤ

def embedIndex (d : ℕ) : Variables d → Fin 2 ⊕ Exponent := Sum.map id Subtype.val

def witness (p : Parameters d) : FibreFamily.Test := MvPolynomial.rename (embedIndex d) p

def point (d : ℕ) (j : Fin 2) : Parameters d := MvPolynomial.X (.inl j)

def equation (d : ℕ) : MvPolynomial (Fin 2) (Parameters d) :=
  ∑ e : ↥(shape d), MvPolynomial.monomial (e : Exponent) (MvPolynomial.X (.inr e))

def flags (d : ℕ) (κ : Fin 2 → ℕ) :=
  Osculation.tests (equation d) (point d) κ ×ˢ
    Osculation.tests (equation d) (point d) (κ ∘ flip)

def flag (p : Parameters d × Parameters d) :=
  witness p.1 * (witness p.2).turned

/-- The eventual tests have fixed integer coefficients and remain in
the same finite parameter ring as the degree caps grow. -/
def Witnesses : Prop :=
  ∀ κ : Fin 2 → ℕ, 0 < κ 0 + κ 1 → ∃ p ∈ flags d κ, H.passes (flag p)

variable (Q : ∀ i, Control (H.site i))

def values : Fin 2 ⊕ Exponent → data H Q :=
  Sum.elim (fun j => ⟨_,point_mem H Q j⟩) (fun e => ⟨_,scalar_mem H Q e⟩)

def specialize : Parameters d →+* data H Q :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (values H Q ∘ embedIndex d)

def full : FibreFamily.Test →+* data H Q :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (values H Q)

theorem full_witness (p : Parameters d) : full H Q (witness p) = specialize H Q p := by
  rw [full,witness,MvPolynomial.eval₂Hom_rename]
  rfl

theorem specialization (p : FibreFamily.Test) :
    U.take (H.test Q p) = full H Q p := by
  change _ = (data H Q).subtype (full H Q p)
  rw [H.take_test,full,MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) _ rfl
  funext a
  cases a with
  | inl j => rfl
  | inr e => exact H.coeff Q e

theorem polynomial : ((equation d).map (specialize H Q)).map (data H Q).subtype =
    H.equation Q := by
  rw [equation,map_sum,map_sum,FibreFamily.Sequence.equation]
  conv => rhs; rw [← sum_attach]
  refine sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.map_monomial,MvPolynomial.map_monomial,specialize,
    MvPolynomial.eval₂Hom_X']
  rfl

theorem origin_point (j : Fin 2) :
    PowerSeries.constantCoeff (path H Q j) = specialize H Q (point d j) := by
  rw [point,specialize,MvPolynomial.eval₂Hom_X',← PowerSeries.coeff_zero_eq_constantCoeff]
  apply Subtype.ext
  rw [path_coeff]
  change _ = U.take (H.source.coordinate j)
  simp [jet]

theorem test_sample (p : FibreFamily.Test) : H.test Q p ∈ (tape H).samples := by
  apply Tape.sample_poly
  rintro (j|e)
  · exact point_sample H j
  exact scalar_sample H Q e

theorem integral_full {V : Value (data H Q)}
    (hV : (Gauge.primary (tape H) (data H Q)).Reads V)
    (p : FibreFamily.Test) : V.high (full H Q p) 0 := by
  change full H Q p ∈ V.integral
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [full,MvPolynomial.eval₂Hom_C]
    exact intCast_mem _ z
  | add p q hp hq => rw [map_add]; exact V.integral.add_mem _ _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    apply V.integral.mul_mem _ _ hp
    rw [full,MvPolynomial.eval₂Hom_X']
    cases i with
    | inl j => exact point_integral H Q hV j
    | inr e => exact scalar_integral H Q hV e

theorem integral {V : Value (data H Q)}
    (hV : (Gauge.primary (tape H) (data H Q)).Reads V)
    (p : Parameters d) : V.high (specialize H Q p) 0 := by
  rw [← full_witness]
  exact integral_full H Q hV _

end Geometric

end BeyondBox.CurveValuation
