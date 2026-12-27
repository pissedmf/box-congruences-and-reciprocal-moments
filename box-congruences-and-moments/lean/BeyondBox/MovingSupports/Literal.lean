module

public import BeyondBox.MovingSupports.Generic
public import BeyondBox.MovingSupports.Span

/-!
# A nonconstant affine equation and equality of actual rational spans
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.MovingSupports

namespace MovingChart

variable {P Y J : Type} {N : ℕ} {S : SupportSystem P Y}
    {y : ℕ → Y} {X : ℕ → ℝ} {a b : ℝ} {A : ℕ → Finset P}
    {coords : P → Fin N → ℚ}
    {transverse : ℕ → (p : ℕ) → Coeff N p → P → Prop}
    {F : ℕ → Set P} {degree : ℕ → (P → ℚ) → Prop}

/-- Good reduction, incidence and a nonzero derivative on a
specified fibre tangent vector, together with their geometric meaning. -/
def regular (G : MovingChart X a b A F degree transverse)
    (i p : ℕ) (w : Coeff N p) (x : P) : Prop :=
  (G.red i).good p x ∧ value ((G.red i).point p x) w = 0 ∧
    slope ((G.red i).tangent p x) w ≠ 0 ∧ transverse i p w x

private def strengthen (G : MovingChart X a b A F degree transverse) :
    MovingChart X a b A F degree G.regular where
  red := G.red
  C := G.C
  nonneg := G.nonneg
  sites := G.sites
  smooth := by
    filter_upwards [G.smooth] with i hi p hp x hx hg
    obtain ⟨h₁,h₂⟩ := hi p hp x hx hg
    exact ⟨h₁,fun w hw hw' ↦ ⟨hg,hw,hw',h₂ w hw hw'⟩⟩

/-- The chosen affine equation has a nonzero linear part.
Take all sites with good reduction and the specified transversality
property. Their evaluations span the same rational space as the fibre. -/
theorem span_selection (G : MovingChart X a b A (S.points ∘ y) (Degree coords) transverse)
    (g : Growth X a b A) (hb : UniformBarthe)
    (he : S.GeometricEscape A y) (hd : S.Decomposition)
    {B : ℕ} (hy : ∀ i, S.degree (y i) ≤ B)
    (hcut : ∀ D, ∃ K, ∀ f, Degree coords D f → S.cut K {x | f x = 0})
    (h : ProjectedCurve S y G ∨ GenericCoordinates S y G)
    (D Nmin : ℕ) (v : P → J → ℚ) (hv : Evaluations v (Degree coords D)) :
    ∀ᶠ i in atTop, ∃ p : ℕ, p.Prime ∧ Nmin ≤ p ∧
      X i ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ X i ^ b ∧
      ∃ w : Coeff N p, (∃ j : Fin N, w j.succ ≠ 0) ∧
        sampleSpace v ((A i).filter (G.regular i p w)) =
          Submodule.span ℚ (v '' S.points (y i)) := by
  have h' : ProjectedCurve S y G.strengthen ∨ GenericCoordinates S y G.strengthen := h
  have hsel := G.strengthen.geometric_select g hb he hd hy hcut h' D Nmin
  filter_upwards [hsel,G.sites,g.common Nmin 0 0 0] with i hi hs ha
  obtain ⟨p,hp,hp',hlo,hhi,w,_,U,hu,hr,hf⟩ := hi
  let T := (A i).filter (G.regular i p w)
  have ht : U ⊆ T := fun x hx ↦ mem_filter.mpr ⟨hu hx,hr x hx⟩
  have hsp : sampleSpace v T = Submodule.span ℚ (v '' S.points (y i)) :=
    hv.subspace _ _ (fun x hx ↦ hs x (mem_filter.mp hx).1)
      (fun f hfd hz ↦ hf f hfd fun x hx ↦ hz _ (ht hx))
  have hne : T.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A i).card by exact_mod_cast ha.2.1)
    have hmem : v x ∈ Submodule.span ℚ (v '' S.points (y i)) :=
      Submodule.subset_span ⟨x,hs x hx,rfl⟩
    rw [← hsp] at hmem
    by_contra h0
    exact hv.nonzero x (by simpa [sampleSpace,not_nonempty_iff_eq_empty.mp h0] using hmem)
  refine ⟨p,hp,hp',hlo,hhi,w,?_,hsp⟩
  obtain ⟨x,hx⟩ := hne
  have hx' : G.regular i p w x := (mem_filter.mp hx).2
  by_contra! hz
  exact hx'.2.2.1 (by simp [slope,hz])

end MovingChart
end BeyondBox.MovingSupports
