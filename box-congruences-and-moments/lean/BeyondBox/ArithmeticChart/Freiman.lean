module

public import BeyondBox.ArithmeticChart.Covers
public import BeyondBox.ArithmeticChart.Comparison

/-!
# Reduction of the additive input to the published coset-progression theorem
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

/-- Green and Ruzsa, *Freiman's theorem in an arbitrary abelian group*,
Theorem 1.1, specialized to the vector groups used here. The rank and
size bounds are parameters, so no effective constant is required. -/
def GreenRuzsa (W : Type*) [Fintype W] (K : ℝ) (r : ℕ) (C : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Finset (W → ZMod p)), S.Nonempty → Doubling S K →
    ∃ n ≤ r, Nonempty (CosetProgression n S C)

variable {J : Type*} [Fintype J] [DecidableEq J] {W : J → Type*}
  [∀ j, Fintype (W j)] {r : J → ℕ} {C : J → ℝ} {K ε : ℝ}
  {Λ : Finset (J → ℕ)} {d : ℕ} {pairs : Datum → Prop}

abbrev expanded (W : J → Type*) (r : J → ℕ) (i : J) := Fin (r i) ⊕ W i

omit [Fintype J] [DecidableEq J] in
theorem progressions (h : ∀ i, GreenRuzsa (W i) K (r i) (C i)) :
    ProgressionCover (expanded W r) W C K := by
  intro p hp S hn hs
  have hg (i : J) : ∃ (w : Widths (expanded W r i))
      (u : (expanded W r i → ℤ) →+ (W i → ZMod p)) (b : W i → ZMod p),
      Set.InjOn (fun x => u x + b) w.grid ∧
      (∀ y ∈ S i, ∃ x ∈ w.grid, u x + b = y) ∧ (w.grid.card : ℝ) ≤ C i * (S i).card := by
    obtain ⟨n,h₁,⟨g⟩⟩ := h i p (S i) (hn i) (hs i)
    exact enclose g h₁
  choose w u b hu hv hw using hg
  exact ⟨⟨w,u,b,hu,hv,hw⟩⟩

/-- The sparse set estimate with the coset formulation of the
additive input. No chart arithmetic or subgroup encoding is assumed. -/
theorem structured_of_cosets (hw : Path.Window Λ) (hd : Degree Λ d)
    (hV : Truncated pairs) (hm : (blocks W hw hd).Realizations pairs (expanded W r) d)
    (he : 0 < ε) (hc : ∀ i, 0 ≤ C i) (h : ∀ i, GreenRuzsa (W i) K (r i) (C i)) :
    SetEstimate W Λ (BaseCase.equations (blocks W hw hd)) K ε :=
  structured hw hd hV hm he hc (progressions h)

end BeyondBox.ArithmeticChart
