module

public import BeyondBox.SupportModels.Realize

/-!
# Measured models with a single denominator on the root cover
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open BeyondBox.BaseCase BeyondBox.Sparse BeyondBox.Height

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {K N d r : ℕ} {δ σ : ℝ}
  {X : Inputs D W} {V : Fibre X.S (Σ j, D j)}
  {L : Layout ι W Λ} {B : Base V} {G : B.Chart r (L.Slots D)}
  {O : G.Y.datum.Point → Prop} {A : G.Lifts O}

namespace Roots

def denominator (d m : ℕ) := 2 * d * m * m

def numerator (d m : ℕ) (u : J → Fin (m+1)) (j : J) :=
  2 * d * (m-1) * (u j).val + m

omit [Fintype J] [DecidableEq J] in
theorem clear {m : ℕ} (hd : 0 < d) (hm : 1 < m) (u : J → Fin (m+1)) (j : J) :
    (numerator d m u j:ℝ) / denominator d m = net d m u j := by
  have h₁ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h₂ : (0:ℝ) < m := Nat.cast_pos.mpr (zero_lt_one.trans hm)
  simp only [numerator,denominator,Sparse.net,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub hm.le,Nat.cast_one,Nat.cast_ofNat]
  field_simp

variable {pairs : FixedPair → Prop}

/-- This version of the external input is independent of the rounding
parameter, the degree bound, and the final prime-system constants. -/
def Geometry (pairs : FixedPair → Prop) (L : Layout ι W Λ)
    (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] :=
  ∀ w : ℕ, 0 < w → ∀ a : J → ℕ, (∀ i, 0 < a i) →
    ∀ K N : ℕ, 3 < K → 2 ≤ N → GeometryInput pairs L D (fun i => (a i:ℝ)/w) K N

theorem geometries (h : Geometry pairs L D) (hd : 0 < d) : Geometries pairs L D d := by
  intro m hm u _ K N hk hn
  have h₀ : 0 < m := zero_lt_one.trans hm
  have hw : 0 < denominator d m := by unfold denominator; positivity
  have ha (i) : 0 < numerator d m u i := by unfold numerator; positivity
  have he : (fun i => (numerator d m u i:ℝ) / denominator d m) = net d m u :=
    funext (clear hd hm u)
  rw [← he]
  exact h _ hw _ ha K N hk hn

theorem models (h : Geometry pairs L D) (hd : 0 < d) :
    L.Realizations (FixedPair.dataOf pairs) D d := realizations (geometries h hd)

theorem primeInput {F : Family W} (h : Nonempty ι → Geometry pairs L D)
    (hF : L.Presents F) (hd : 0 < d) (hV : ∀ Y, pairs Y → Y.inequality) :
    PrimeInput D F Λ d :=
  prime (fun hι => geometries (h hι) hd) hF hd hV

end Roots

end BeyondBox.SupportModels
