module

public import BeyondBox.CurveValuation.Models
public import BeyondBox.CurveValuation.Source

/-!
# The obstruction for the original plane equation and the normalized arc
-/

@[expose] public section

noncomputable section

open Filter Polynomial BeyondBox.Size
open scoped Classical

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι} {T : Tape U} {K : Subfield U.Limit}
    {E : Type} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] [IsAlgClosed E]
    {D : Value K} {γ : Fin 2 → ℝ} {w : PowerSeries E}
    {u : Fin 2 → E[X]} {z : Fin 2 → PowerSeries K}

/-- The excessive-contact pair on the reduced equation, constructed
before imposing any tests at the initial point. -/
theorem Bounds.recover (h : Bounds T K γ z) (A : Plan T K)
    (hd : (Gauge.primary T K).Reads D)
    (hp : Series.Parameter u w)
    (hz : ∀ i, aeval w (u i) = PowerSeries.map (algebraMap K E) (z i))
    (hc : ∀ i n, (u i).coeff n ∈ Set.range (algebraMap K E))
    (hγ : ∀ i, 0 ≤ γ i) (hg : γ 0+γ 1 < 1)
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (P : MvPolynomial (Fin 2) R) (x : Fin 2 → R) (q : R →+* K)
    (hq : ∀ a, D.high (q a) 0) (hx : ∀ i, PowerSeries.constantCoeff (z i) = q (x i))
    (he : Series.High D.scale (MvPolynomial.aeval z (P.map q)) 1)
    : ∃ (V : Value E) (q' : R →+* V.scale.ring),
        (∀ x, V.v (algebraMap K E x) = D.v x) ∧
        V.scale.ring.subtype.comp q' = (algebraMap K E).comp q ∧
        ∃ d : Fin 2 → ℕ, 0 < d 0+d 1 ∧
          Osculation.Exceptional (P.map (V.scale.red.comp q')) (V.scale.red.comp q' ∘ x) d := by
  obtain ⟨V,hV⟩ := D.extend E
  let φ := algebraMap K E
  let q' : R →+* V.scale.ring :=
    (φ.comp q).codRestrict V.scale.ring (fun a =>
      Value.preserve hV (hq a))
  have hm : V.scale.ring.subtype.comp q' = φ.comp q := rfl
  let m := (u 0).natDegree + (u 1).natDegree
  have hd' (i : Fin 2) : (u i).natDegree ≤ m := by fin_cases i <;> simp [m]
  have h₀ (i : Fin 2) : (u i).eval 0 = q' (x i) := by
    rw [← origin hp.zero,hz,mapConstant,hx]
    rfl
  have hh : Series.High V.scale (MvPolynomial.aeval (fun i => aeval w (u i))
      (P.map (V.scale.ring.subtype.comp q'))) 1 := by
    rw [hm,← MvPolynomial.map_map]
    have hz' : (fun i => aeval w (u i)) = PowerSeries.map φ ∘ z := funext hz
    rw [hz',← arc_change]
    exact Value.series hV he
  have hi := h.primary hd hV hz
  have hb (i) : Series.Bdd V.scale (aeval w (u i)) := ⟨0,hi i⟩
  have hbd := Osculation.bounds (D := V.scale) (u := u) hγ
    (fun i => hp.transfer V.real hb (hi i))
    (fun i n hn => Osculation.control hp (h.models A hd hV hz hc i n hn))
  rw [← Series.composed,← MvPolynomial.map_map] at hh
  obtain ⟨d,_,hg'⟩ := Osculation.recover (P.map q') (q' ∘ x) hd'
    (not_forall.mpr hp.active) h₀ hbd hγ hg (hp.transfer V.real hb hh)
  rw [MvPolynomial.map_map] at hg'
  refine ⟨V,q',hV,hm,d,?_,hg'⟩
  obtain ⟨f,_,⟨hf,_⟩,i,hi⟩ := hg'
  have hle : d i ≤ d 0+d 1 := by fin_cases i <;> simp
  exact (Nat.pos_of_ne_zero hi).trans_le ((hf i).trans hle)

end BeyondBox.CurveValuation
