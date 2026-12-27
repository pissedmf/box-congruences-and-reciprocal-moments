module

public import BeyondBox.CurveValuation.Levels
public import BeyondBox.CurveValuation.Divide
public import BeyondBox.FibreFamily.Limit
public import BeyondBox.FibreFamily.TestData

/-!
# The Gauss tape of the given contact sequence
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Jet BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}

local instance moduleIntEmbeddings : Module ℤ U.Limit := AddCommGroup.toIntModule _

namespace Geometric

variable (H : FibreFamily.Sequence U d N γ)

abbrev tape : Tape U where
  A := H.A
  z := H.z
  m := H.m
  positive i := (H.scaling i).positive
  unit i := (H.gauss i).exact_z
  v i := (ofScale (H.gauss i).realOrders).restrict (H.A i).subtype
  test i p t := ((H.gauss i).test p t).trans (forall_congr' fun n =>
    (level (H.gauss i).realOrders).trans (Value.high_restrict (ofScale (H.gauss i).realOrders)
      (H.A i).subtype (x := p.coeff n) (r := t)).symm)

theorem coefficient (i : ι) (a : H.A i) (r : ℝ) :
    (U.D i).high a r ↔ ((tape H).v i).high a r :=
  (level (H.gauss i).realOrders).trans (Value.high_restrict (ofScale (H.gauss i).realOrders)
    (H.A i).subtype (x := a) (r := r)).symm

theorem finite_depth (i : ι) (t : ℝ) (ht : 0 ≤ t) :
    ∃ W : Value (U.F i), Depth (U.D i) W.scale (H.A i) (H.z i) t ∧
      ∀ p : Polynomial (H.A i), W.v (aeval (H.z i) p) = (((tape H).v i).gauss t).v p := by
  let alg : Algebra (Polynomial (H.A i)) (U.F i) :=
    (aeval (H.z i) : Polynomial (H.A i) →ₐ[H.A i] U.F i).toRingHom.toAlgebra
  have hfrac : IsFractionRing (Polynomial (H.A i)) (U.F i) := (H.gauss i).fraction
  obtain ⟨W,hw⟩ := @Poly.rational (H.A i) (U.F i) _ _ ((tape H).v i)
    (((tape H).v i).gauss t) alg hfrac
  have he (p : Polynomial (H.A i)) :
      W.v (aeval (H.z i) p) = (((tape H).v i).gauss t).v p := hw p
  refine ⟨W,⟨?_,?_,ht⟩,he⟩
  · intro x hx r hr hn
    have hg := he (C ⟨x,hx⟩)
    rw [aeval_C,Poly.constant] at hg
    change W.v x = _ at hg
    rw [hg]
    exact (coefficient H i ⟨x,hx⟩ r).mp hr (fun hz => hn (congrArg Subtype.val hz))
  have hg := he X
  rw [aeval_X,Value.variable_value] at hg
  exact hg ▸ W.exact (H.gauss i).exact_z.nz

end Geometric

end BeyondBox.CurveValuation
