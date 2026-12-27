module

public import BeyondBox.CurveValuation.Exclude
public import BeyondBox.CurveValuation.Pass

/-!
# Excluding a family with excess low dimension and surviving tests
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Jet BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}

local instance moduleIntLocal : Module ℤ U.Limit := AddCommGroup.toIntModule _

namespace Geometric

variable (H : FibreFamily.Sequence U d N γ)

/-- The determinant-to-osculation conclusion of the combined paper.
The starting point and plane coefficients are the reductions under q
of the original limiting data. -/
theorem osculation {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : U.Limit →+* L) (hr : Eliminant.Family.Projection L)
    (Q : ∀ i, Control (H.site i)) :
    ∃ (D : Value (data H Q)) (V : Value (AlgebraicClosure (data H Q)))
      (q : Parameters d →+* V.scale.ring),
      (Gauge.primary (tape H) (data H Q)).Reads D ∧
      (∀ x, V.v (algebraMap (data H Q) (AlgebraicClosure (data H Q)) x) = D.v x) ∧
      V.scale.ring.subtype.comp q =
        (algebraMap (data H Q) (AlgebraicClosure (data H Q))).comp (specialize H Q) ∧
      ∃ κ : Fin 2 → ℕ, 0 < κ 0+κ 1 ∧
        Osculation.Exceptional ((equation d).map (V.scale.red.comp q))
          (V.scale.red.comp q ∘ point d) κ := by
  let := U.char_zero H.grows
  let K := data H Q
  let : Countable K := countable H Q
  let E := AlgebraicClosure K
  have hw := within H Q
  obtain ⟨A⟩ := Plan.prepare hw
  obtain ⟨D,hD⟩ := Gauge.primary_reads K hw
  obtain ⟨u,w,⟨hp⟩,hz,hc⟩ := source_parameter H.source (E := E) K (small H Q)
    φ H.grows H.width hr
  have hn (j : Fin 2) : 0 ≤ γ j := by
    obtain ⟨i,_⟩ := (Eventually.of_forall (f := (U.l : Filter ι)) (fun _ => trivial)).exists
    exact ((H.site i).motion j).nonnegative
  obtain ⟨V,q,hV,hq,he⟩ := (estimates H Q).recover A hD hp hz hc hn H.strict
    (equation d) (point d) (specialize H Q) (integral H Q hD) (origin_point H Q)
    (equation_depth H Q hD _ (polynomial H Q))
  exact ⟨D,V,q,hD,hV,hq,he⟩

theorem impossible {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : U.Limit →+* L) (hr : Eliminant.Family.Projection L)
    (Q : ∀ i, Control (H.site i))
    (hf : H.frozen) (ht : Witnesses H) : False := by
  obtain ⟨D,V,q,hD,hV,hm,κ,hκ,hg⟩ := osculation H φ hr Q
  have : IsAlgClosed V.scale.Res := residue_closed V.scale
  apply (Osculation.criterion (equation d) (point d) κ (V.scale.red.comp q)).mpr _ hg
  obtain ⟨b,hb,hb'⟩ := test_units H Q hD hf ht κ hκ
  refine ⟨b,hb,(V.scale.unit_iff _).mpr ?_⟩
  change V.scale.Exact ((V.scale.ring.subtype.comp q) b) 0
  rw [hm,RingHom.comp_apply,← equal_values (D.exact hb'.nz) hb']
  exact Value.precise hV hb'.nz

end Geometric

end BeyondBox.CurveValuation
