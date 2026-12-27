module

public import BeyondBox.CurveValuation.Universal
public import BeyondBox.CurveValuation.Survive

/-!
# Nonvanishing of the tests on the normalized arc
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Jet BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}

local instance moduleIntPass : Module ℤ U.Limit := AddCommGroup.toIntModule _

namespace Geometric

variable (H : FibreFamily.Sequence U d N γ)

open Stage

variable (Q : ∀ i, Control (H.site i))

theorem visible {V : Value (data H Q)}
    (hV : (Gauge.primary (tape H) (data H Q)).Reads V)
    (hf : H.frozen) (p : FibreFamily.Test) (hp : H.passes p) :
    V.scale.Exact (full H Q p) 0 := by
  let S := Stage ι (data H Q)
  have hs (s : S) : 0 < rho s / (H.m s.2:ℝ) :=
    div_pos (Stage.pos s) ((tape H).pos _)
  choose W hw hv using fun s : S =>
    finite_depth H s.2 (rho s / (H.m s.2:ℝ)) (hs s).le
  have he (s : S) (a : (tape H).Code) :
      (W s).v (U.read s.2 ((tape H).token a)) =
        ((Gauge.primary (tape H) (data H Q)).atIndex s).v ((tape H).read s.2 a) :=
    hv s ((tape H).read s.2 a)
  apply Gauge.survives hV W he (test_sample H Q _) _ (specialization H Q p)
  intro ε hε
  apply Stage.lift
  refine Eventually.of_forall fun a => ?_
  let ρ := 1 / ((a.2:ℝ)+1)
  have hρ : 0 < ρ := by unfold ρ; positivity
  filter_upwards [H.survives Q hf p hp hρ (mul_pos hε hρ)] with i hi
  exact hi (W (a,i)).scale (hw (a,i))

theorem test_units {V : Value (data H Q)}
    (hV : (Gauge.primary (tape H) (data H Q)).Reads V)
    (hf : H.frozen) (ht : Witnesses H) :
    ∀ κ : Fin 2 → ℕ, 0 < κ 0 + κ 1 → ∃ p ∈ Osculation.tests (equation d) (point d) κ,
      V.scale.Exact (specialize H Q p) 0 := by
  intro κ hk
  obtain ⟨p,hp,hx⟩ := ht κ hk
  have h := visible H Q hV hf (flag p) hx
  rw [flag,map_mul,full_witness] at h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h.nz
  have hv := equal_values (V.exact h.nz) h
  rw [V.mul h₁ h₂] at hv
  have hu : V.v (specialize H Q p.1) = 0 :=
    by linarith [integral H Q hV _ h₁,integral_full H Q hV _ h₂]
  exact ⟨p.1,(mem_product.mp hp).1,hu ▸ V.exact h₁⟩

end Geometric

end BeyondBox.CurveValuation
