module

public import BeyondBox.PlaneDeformation.Atlas
public import BeyondBox.PlaneDeformation.Assembly

/-!
# The two signs of the simultaneous diagonal height
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Asymptotic Geometry Support SupportModels LocalHeights
open BeyondBox.Height PlaneEstimate

namespace Atlas

variable {D : Index → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {X : Inputs D PlaneRows} {d E N r : ℕ} {δ σ : ℝ} {θ : Index → ℝ}
  {V : Fibre X.S (Σ i, D i)} {B : SupportModels.Base V}
  {G : B.Chart r (Slots D d)} {pairs : FixedPair → Prop}
  {R : Relative.Resolution pairs G} {O : G.Y.datum.Point → Prop}

variable (Y : Atlas R θ E N) (A : G.Lifts O) (σ)

theorem bounded (hd : X.Controlled θ) (hθ : ∀ i, 0 < θ i)
    (j : Index) (U : Slope.Space Y.ambient.F (Fin (rank D j)))
    (hU : Slope.Defined Y.ambient.group U) :
    ∃ c : ℝ, ∀ᶠ z in Sampling.along A (Gate X E σ),
      Y.H.heights A ((Y.ambient.E j).det U) z ≤ c := by
  obtain ⟨c,hc,bad,hm⟩ := Y.frames j U hU
  refine ⟨c + Real.log (Exterior.upper (D j)) + bad.card*c + Real.log (Inputs.cap (D j)),?_⟩
  filter_upwards [Sampling.valid A (Gate X E σ),
    (ordinary_lift A (Gate X E σ)).eventually hm,
    outside (X := X) (E := E) (σ := σ) A bad,
    outside (X := X) (E := E) (σ := σ) A Y.I.frames.bad] with w hw hz hb he
  let z := Sampling.view A w
  let p := X.S.N z.i
  have hp : p.Prime := (X.prime z.i).out
  obtain ⟨Q⟩ := hz p hp hb (X.g z.i j)
  have hu : Y.I.corrected.norm p (here A w) = (p:ℝ)⁻¹ :=
    Y.I.order hp he _ (B.prime_eq z.i) hw.valid
  obtain ⟨b,hb'⟩ := hw.recorded
  exact (Q.frame (a := X.a z.i j) hc (Local.width_le hw.inside j)
    (fun x _ => reduced (X.a z.i) (X.start z.i) b hb' j x) hu).bounded
    (hθ j).le (hd z.i j)

theorem conflict (Q : Settings d θ δ) (Y : Atlas R θ Q.E Q.N)
    (hv : Truncated (FixedPair.dataOf pairs))
    (hh : Gap (Slots D d) B.D.E.P.slope σ (Height.weight Index δ) r)
    (hd : X.Controlled θ) (hl : (Sampling.along A (Gate X Q.E σ)).NeBot) : False := by
  let v (z) := Real.log (X.S.N (Sampling.idx A z))
  have hu : Tendsto v (Sampling.along A (Gate X Q.E σ)) atTop :=
    X.growing.comp (Sampling.large A _)
  have hs := Y.H.rules A (Gate X Q.E σ) (fun _ h => h.size.1)
  obtain ⟨a,ha,h⟩ := hs.functional hu
  have ht := hu.mono_left (Ultrafilter.of_le _)
  have hi (j) : (Y.ambient.E j).Invariant a := by
    intro γ hγ W
    exact (h _).eq (h _) ht (Y.H.same A (Gate X Q.E σ) _ _ (Y.permutation j γ hγ W)).ultra
  have hf (j) : (Y.ambient.E j).Test a := by
    intro W hw
    obtain ⟨b,hb⟩ := Y.bounded σ A hd Q.positive j W hw
    exact (h _).bounded ht ⟨b,hb.filter_mono (Ultrafilter.of_le _)⟩
  have h₁ := Y.positive Q a ha hi hf
  obtain ⟨H⟩ := Y.H.diagonal Y.T Y.I.Z (Height.weight Index δ) A (Gate X Q.E σ) σ
    hh.1 (fun _ => rfl) (fun _ hz => hz.size)
  have hn := H.negative hh (by unfold Height.weight; have := Q.small; positivity)
    (fun z => Nat.lt_trans Nat.one_pos (X.S.large (Sampling.idx A z))) hv
  have h₂ : a (Y.mainClass δ) ≤ -1 := (h _).upper ht hn.ultra
  linarith

end Atlas

end BeyondBox.PlaneDeformation
