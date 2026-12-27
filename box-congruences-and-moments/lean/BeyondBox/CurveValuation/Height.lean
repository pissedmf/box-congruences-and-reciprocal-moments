module

public import BeyondBox.CurveValuation.Data
public import BeyondBox.CurveValuation.Models

/-!
# The two lower estimates from the same contact representatives
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Jet BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}

local instance moduleIntHeight : Module ℤ U.Limit := AddCommGroup.toIntModule _

namespace Geometric

variable (H : FibreFamily.Sequence U d N γ)

variable (Q : ∀ i, Control (H.site i))

theorem floors : Tendsto (fun i => -((H.b i:ℝ) / H.m i)) U.l (𝓝 0) := by
  simpa only [neg_zero] using H.tendsto.neg

theorem estimates : Bounds (tape H) (data H Q) γ (path H Q) := by
  intro P V hV j n
  apply hV.motion (poles H) H.tendsto (floors H)
  intro η hη
  obtain ⟨y,hy,he⟩ := H.jet_approx j n hη
  refine ⟨y,hy.trans (path_coeff H Q j n).symm,?_⟩
  filter_upwards [he] with i hi
  obtain ⟨p,hp,hd,hg⟩ := hi
  refine ⟨p,hp,hd,fun c => (coefficient H i _ _).mp ?_⟩
  rw [← neg_div]
  exact hg c

variable {V : Value (data H Q)} (hV : (Gauge.primary (tape H) (data H Q)).Reads V)

include hV in
theorem scalar_integral (e : Exponent) :
    V.high ⟨U.take (H.scalar Q e),scalar_mem H Q e⟩ 0 := by
  have he := hV.lower (x := ⟨_,scalar_mem H Q e⟩) (y := H.scalar Q e)
    (c := complexity d e) rfl (scaled_poles H (d+1)) (scaled_tends H (d+1))
    (floors H) (Eventually.of_forall (scalar_data H Q e))
  rwa [Gauge.primary_loss,mul_zero] at he

include hV in
theorem point_integral (j : Fin 2) :
    V.high ⟨U.take (H.source.coordinate j),point_mem H Q j⟩ 0 := by
  have h : V.high (PowerSeries.coeff 0 (path H Q j)) (-(γ j) *
      (Gauge.primary (tape H) (data H Q)).loss) := estimates H Q _ _ hV j 0
  have he : PowerSeries.coeff 0 (path H Q j) =
      ⟨U.take (H.source.coordinate j),point_mem H Q j⟩ := by
    apply Subtype.ext
    rw [path_coeff]
    simp [jet]
  rwa [Gauge.primary_loss,mul_zero,he] at h

include hV in
theorem equation_depth (P : MvPolynomial (Fin 2) (data H Q))
    (hP : P.map (data H Q).subtype = H.equation Q) :
    Series.High V.scale (MvPolynomial.aeval (path H Q) P) 1 := by
  let := U.char_zero H.grows
  intro n
  let w := PowerSeries.coeff n (MvPolynomial.aeval (path H Q) P)
  have h₀ : H.source.direction.XY = fun j => U.take (H.source.coordinate j) :=
    funext (coordinates H)
  have hw : (w:U.Limit) = jet H.source.direction.main n
      (MvPolynomial.eval (fun j => U.take (H.source.coordinate j)) (H.equation Q)) /
        (n.factorial:U.Limit) := by
    change (data H Q).subtype (PowerSeries.coeff n _) = _
    rw [← PowerSeries.coeff_map,arc_change,hP,show
      PowerSeries.map (data H Q).subtype ∘ path H Q = motion H.source.direction from
        restricted_map _ _ _,← h₀]
    change PowerSeries.coeff n (MvPolynomial.aeval
      (expSeries H.source.direction.main ∘ H.source.direction.XY) _) = _
    rw [exact_relation _ _ _ (H.killed Q)]
    exact expCoeff _ _ _
  obtain ⟨y,hy,he⟩ := H.equation_jet Q n
  have hf : Tendsto (fun i => -(((d:ℝ)+1)*(H.b i*(1/(H.m i:ℝ))))) U.l (𝓝 0) := by
    simpa only [mul_zero,neg_zero,mul_one_div] using
      (H.tendsto.const_mul ((d:ℝ)+1)).neg
  apply hV.depth (x := w) (c := (4*d+3:ℕ)) (hy.trans hw.symm)
    (scaled_poles H (d+1)) (scaled_tends H (d+1)) hf
  filter_upwards [he] with i hi
  obtain ⟨p,hp,hd,ha,hg⟩ := hi
  refine ⟨p,hp,?_,ha,fun c => (coefficient H i _ _).mp (hg c)⟩
  change (p.natDegree:ℝ) ≤ ((4*d+3:ℕ):ℝ)*H.m i
  exact_mod_cast hd

end Geometric

end BeyondBox.CurveValuation
