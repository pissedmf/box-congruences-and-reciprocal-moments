module

public import BeyondBox.BaseCase.Sampling

/-!
# Contradiction on a thick sequence of normalized fibres
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

open Asymptotic Geometry Support

variable {X : Inputs D W} {pairs : Datum → Prop} {E : Sites (Σ j, D j)}

def separation (D : J → Type*) [∀ j, Fintype (D j)] (α : ℝ) :=
  α / (2 * (Fintype.card (Σ j, D j):ℝ)^2)

theorem exclude (h : L.Presents F) (hv : Truncated pairs)
    (H : Accepted F K X E) (hd : X.Controlled θ)
    {ρ : ℚ} (P : Contact.Parameters L.Γ L.b θ K N ρ δ)
    (ha : 0 < α) (hn : 0 < Fintype.card (Σ j, D j))
    (hs : Height.weight ι δ < separation D α)
    (hm : L.Models pairs D θ K N δ (separation D α)) (he : Many X.S α E) : False := by
  obtain ⟨T,hT⟩ := obtain_support H.bounded ha he hn
  obtain ⟨C,hC⟩ := hm X T.V
  obtain ⟨r,hr⟩ := gap (L.Slots D) C hs
  obtain ⟨G,hG⟩ := hC r hr.1
  exact G.conflict P hr hd hv (L.sampling h H T hT hG)

end Layout

end BeyondBox.BaseCase
