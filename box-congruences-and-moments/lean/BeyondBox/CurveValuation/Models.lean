module

public import BeyondBox.CurveValuation.Streams
public import BeyondBox.CurveValuation.Residue
public import BeyondBox.Osculation.Parameter

/-!
# Construction of the complete disc models for a normalized pair
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Discs
open scoped Classical Topology

namespace BeyondBox.CurveValuation

open Stage Gauge

variable {ι : Type} {U : Stream ι} {T : Tape U} {K : Subfield U.Limit}
    {E : Type} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    {D : Value K} {V : Value E} {γ : Fin 2 → ℝ} {w : PowerSeries E}
    {u : Fin 2 → E[X]} {z : Fin 2 → PowerSeries K}

def Bounds (T : Tape U) (K : Subfield U.Limit) (γ : Fin 2 → ℝ)
    (z : Fin 2 → PowerSeries K) :=
  ∀ (P : Gauge T K) (D : Value K), P.Reads D →
    ∀ j, Series.High D.scale (z j) (-(γ j) * P.loss)

omit [Algebra.IsAlgebraic K E] in
theorem Bounds.primary (h : Bounds T K γ z) (hd : (Gauge.primary T K).Reads D)
    (he : ∀ x, V.v (algebraMap K E x) = D.v x)
    (hz : ∀ i, aeval w (u i) = PowerSeries.map (algebraMap K E) (z i)) (i : Fin 2) :
    Series.High V.scale (aeval w (u i)) 0 := by
  have hg := h _ _ hd i
  rw [primary_loss,mul_zero] at hg
  rw [hz]
  exact Value.series he hg

theorem Bounds.models (h : Bounds T K γ z) (A : Plan T K) (hd : (Gauge.primary T K).Reads D)
    (he : ∀ x, V.v (algebraMap K E x) = D.v x)
    (hz : ∀ i, aeval w (u i) = PowerSeries.map (algebraMap K E) (z i))
    (hc : ∀ i n, (u i).coeff n ∈ Set.range (algebraMap K E))
    (i : Fin 2) (n : ℕ) (hn : (u i).coeff n ≠ 0) :
    Osculation.Models V.scale w u γ i n := by
  obtain ⟨x,hx⟩ := hc i n
  have hnx : x ≠ 0 := fun h => hn (by rw [← hx,h,map_zero])
  obtain ⟨M,C,hm,hv,hg⟩ := A.stream hd hnx
  refine ⟨Stage ι K,l U K,M,C,D.v x,inferInstance,hm,hv,?_,?_⟩
  · rw [← hx]
    exact Value.precise he hnx
  intro d B hb
  obtain ⟨P,L,hL,ha,hb'⟩ := hg d B hb
  obtain ⟨W,hW⟩ := L.extend E
  refine ⟨L.v x,P.loss,W.scale,W.real,ha,hb',?_,?_⟩
  · rw [← hx]
    exact Value.precise hW hnx
  intro j
  rw [hz]
  exact Value.series hW (h P L hL j)

end BeyondBox.CurveValuation
