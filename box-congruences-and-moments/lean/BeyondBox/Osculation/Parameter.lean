module

public import BeyondBox.Osculation.Witness
public import BeyondBox.Series.Parameter

/-!
# Recovering excessive contact from a single polynomial parameter

Inputs are the parameter at the smooth generic point, the lower bounds
on the original series, and the valuation models for the rational-function
representatives. The coefficient upper bound is derived here.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Generic
open scoped Classical

namespace BeyondBox.Osculation

variable {F : Type} [Field F] {D : Scale F} {K : ℕ}
  {γ : Fin 2 → ℝ} {u : Fin 2 → F[X]} {t : F} {β : ℝ}

open Filter Topology Discs

variable {w : PowerSeries F}

/-- Orders in a bounded family of discs. The inequalities on the last
line concern evaluated series. No upper bounds are postulated. -/
def Models (D : Scale F) (w : PowerSeries F) (u : Fin 2 → F[X])
    (γ : Fin 2 → ℝ) (j : Fin 2) (i : ℕ) : Prop :=
  ∃ (S : Type) (l : Filter S) (M : S → Marks) (C v : ℝ), l.NeBot ∧
    (∀ᶠ n in l, ∑ k, (M n).w k ≤ C) ∧
    Tendsto (fun n => (M n).value) l (𝓝 v) ∧ D.Exact ((u j).coeff i) v ∧
    ∀ d : ∀ n, (M n).Disc, ∀ B : ℝ, (∀ᶠ n in l, (d n).cost ≤ B) →
      ∃ (a b : ℝ) (E : Scale F), Series.RealOrders E ∧
        Tendsto (fun n => (d n).change) l (𝓝 a) ∧ Tendsto (fun n => (d n).loss) l (𝓝 b) ∧
        E.Exact ((u j).coeff i) a ∧
        ∀ r, Series.High E (aeval w (u r)) (-γ r * b)

theorem control [IsAlgClosed F] (p : Series.Parameter u w) {j : Fin 2} {i : ℕ}
    (h : Models D w u γ j i) : Control D ((u j).coeff i) (γ j) := by
  obtain ⟨S,l,M,C,v,hl,hm,hv,he,h⟩ := h
  refine ⟨S,l,M,C,v,hl,hm,lower_of_limits ?_,hv,he⟩
  intro d B hb
  obtain ⟨a,b,E,hE,ha,hb,hc,hg⟩ := h d B hb
  exact ⟨a,b,ha,hb,hc.bound (p.transfer hE (fun r => ⟨_,hg r⟩) (hg j) i)⟩

theorem impossible [IsAlgClosed F] [IsAlgClosed D.Res] (hD : Series.RealOrders D)
    (p : Series.Parameter u w) {R : Type} [CommRing R] [IsNoetherianRing R]
    (P : Plane R) (x : Fin 2 → R) (q : R →+* D.ring)
    (hd : ∀ i, (u i).natDegree ≤ K) (h₀ : ∀ i, (u i).eval 0 = q (x i))
    (hγ : ∀ i, 0 ≤ γ i) (hg : γ 0+γ 1 < 1)
    (hi : ∀ i, Series.High D (aeval w (u i)) 0)
    (hc : ∀ i n, (u i).coeff n ≠ 0 → Models D w u γ i n)
    (h : Series.High D (MvPolynomial.aeval (fun i => aeval w (u i))
      (P.map (D.ring.subtype.comp q))) 1)
    (ht : ∀ d : Fin 2 → ℕ, (∀ i, d i ≤ K) → ∃ b ∈ tests P x d, D.red (q b) ≠ 0) : False := by
  have hn : ¬∀ i, (u i).natDegree = 0 := not_forall.mpr p.active
  have hb (i) : Series.Bdd D (aeval w (u i)) := ⟨0,hi i⟩
  rw [← Series.composed] at h
  exact excluded P x q hd hn h₀ hγ hg (fun i => p.transfer hD hb (hi i))
    (fun i n h₁ => control p (hc i n h₁)) (p.transfer hD hb h) ht

end BeyondBox.Osculation
