module

public import BeyondBox.CurveValuation.Primary

/-!
# Lower bounds from Taylor and contact representatives
-/

@[expose] public section

noncomputable section

open Filter Polynomial BeyondBox.Size BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

open Stage

variable {ι I : Type} {U : Stream ι} {T : Tape U}

namespace Gauge

variable {P : Gauge T I} {p q : T.Code} {r t : ℝ}

variable {K : Subfield U.Limit} {D : Value K} {b : ι → ℕ} {f : ι → ℝ}
    {x : K} {y : U.Ring} {c : ℝ}

theorem Reads.lower (h : P.Reads D) (he : U.take y = x)
    (hb : T.Bounded b) (ht : Tendsto (fun i => (b i:ℝ)/T.length i) U.l (𝓝 0))
    (hf : Tendsto f U.l (𝓝 0))
    (hp : ∀ᶠ i in U.l, ∃ p : Polynomial (T.A i),
      U.read i y = aeval (T.z i) p / T.z i ^ b i ∧
      (p.natDegree:ℝ) ≤ c * T.length i ∧ ∀ n, (T.v i).high (p.coeff n) (f i)) :
    D.high x (-c * P.loss) := by
  intro hx
  obtain ⟨p,hr,hd⟩ := Tape.represent (y := y) (c := c)
    (R := fun i p => ∀ n, (T.v i).high (p.coeff n) (f i)) hb hp
  rw [he] at hr
  have hg := h x hx (Tape.shift_ne hb) hr (P.shift hb ht)
  rw [add_zero] at hg
  exact hg.lower hf hd rfl

theorem Reads.depth (h : (primary T I).Reads D) (he : U.take y = x)
    (hb : T.Bounded b) (ht : Tendsto (fun i => (b i:ℝ)/T.length i) U.l (𝓝 0))
    (hf : Tendsto f U.l (𝓝 0))
    (hp : ∀ᶠ i in U.l, ∃ p : Polynomial (T.A i),
      U.read i y = aeval (T.z i) p / T.z i ^ b i ∧
      (p.natDegree:ℝ) ≤ c * T.length i ∧ X^(T.m i+b i) ∣ p ∧
        ∀ n, (T.v i).high (p.coeff n) (f i)) : D.high x 1 := by
  intro hx
  obtain ⟨p,hr,hd⟩ := Tape.represent (y := y) (c := c)
    (R := fun i p => X^(T.m i+b i) ∣ p ∧ ∀ n, (T.v i).high (p.coeff n) (f i)) hb hp
  rw [he] at hr
  have hg := h x hx (Tape.shift_ne hb) hr ((primary T I).shift hb ht)
  rw [add_zero] at hg
  exact primary_divisible hf hg (hd.mono fun _ hi => hi.2)

theorem Reads.motion (h : P.Reads D)
    (hb : T.Bounded b) (ht : Tendsto (fun i => (b i:ℝ)/T.length i) U.l (𝓝 0))
    (hf : Tendsto f U.l (𝓝 0))
    (hp : ∀ η : ℝ, 0 < η → ∃ y : U.Ring, U.take y = x ∧
      ∀ᶠ i in U.l, ∃ p : Polynomial (T.A i),
        U.read i y = aeval (T.z i) p / T.z i ^ b i ∧
        (p.natDegree:ℝ) ≤ (c+η) * T.length i ∧ ∀ n, (T.v i).high (p.coeff n) (f i)) :
    D.high x (-c * P.loss) := by
  intro hx
  by_contra! hl
  have hnn : 0 ≤ P.loss := le_max_left _ _
  let η := (-c*P.loss - D.v x)/(P.loss+1)
  have hη : 0 < η := div_pos (sub_pos.mpr hl) (by positivity)
  obtain ⟨y,he,hy⟩ := hp _ hη
  have hk := h.lower he hb ht hf hy hx
  have hm : η * (P.loss+1) = -c*P.loss - D.v x := div_mul_cancel₀ _ (by positivity)
  nlinarith

end Gauge

end BeyondBox.CurveValuation
