module

public import BeyondBox.BaseCase.Endpoint

/-!
# Sparse equations on sets of bounded doubling

The only additive input is the containment conclusion of the abelian
Freiman theorem, with the subgroup written using basis digits of width p.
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

open Geometry

variable {pairs : Datum → Prop} {ε : ℝ}

open scoped Pointwise

def Doubling {U : Type*} (S : Finset (U → ZMod p)) (K : ℝ) :=
  ((S + S).card : ℝ) ≤ K * S.card

def ProgressionCover (D W : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (C : J → ℝ) (K : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Sets W p), (∀ i, (S i).Nonempty) →
    (∀ i, Doubling (S i) K) → Nonempty (Enclosure D S C)

def SetEstimate (W : J → Type*) [∀ j, Fintype (W j)] (Λ : Finset (J → ℕ)) (F : Family W) (K ε : ℝ) : Prop :=
  ∃ (k : ℕ) (B : ℝ), ∀ (p : ℕ) [Fact p.Prime] (S : Sets W p), (∀ i, (S i).Nonempty) →
      (∀ i, Doubling (S i) K) →
      ∀ R : ℕ → Values W p → Prop, F p R →
      ∀ E : Finset (Values W p), E ⊆ Fintype.piFinset S →
        (∀ y ∈ E, R k y) → ∀ θ, Admissible Λ θ →
        (E.card : ℝ) ≤ B * size S ^ ε * shape S θ

theorem transfer (he : 0 < ε)
    {C : J → ℝ} {K : ℝ} (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D W C K)
    (g : ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ GridEstimate D F Λ ε k B (fun _ _ => True)) :
    SetEstimate W Λ F K ε := by
  obtain ⟨k,B,hB,hgrid⟩ := g
  refine ⟨k,B * overhead D C ε,?_⟩
  intro p hp S hn hs R hR E hE hr θ ht
  exact Sparse.sets (p := p) (S := S) (k := k) (Λ := Λ) (R := R)
    (F := F) (K := W) (D := D) (θ := θ) hB he.le hc hgrid
    (h p S hn hs).some hn hR E hE hr ht

/-- Theorem 2, set version. All constants are chosen before the prime,
the equations, the allowed subset of rigid roots, or the real weights. -/
theorem structured (hw : Path.Window Λ) (hd : Degree Λ d) (hV : Truncated pairs)
    (hm : (blocks W hw hd).Realizations pairs D d)
    (A : (blocks W hw hd).chart.Arithmetic D) (he : 0 < ε)
    {C : J → ℝ} {K : ℝ} (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D W C K) :
    SetEstimate W Λ (equations (blocks W hw hd)) K ε :=
  transfer he hc h (grid hw hd hV hm A he)

end BeyondBox.BaseCase
