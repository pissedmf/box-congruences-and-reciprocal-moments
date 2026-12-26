module

public import BeyondBox.BaseCase.Sequence
public import BeyondBox.Geometry.Converse

/-!
# The boundary cases of no digits and no output rows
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

omit [∀ j, Fintype (W j)] in
theorem no_digits (hn : Fintype.card (Σ j, D j) = 0) (ha : 0 < α) :
    Uniform D F θ K α := by
  refine ⟨1,zero_le_one,?_⟩
  intro p hp a R _ g hg _ s T ht _
  rw [one_mul]
  have hv := volume_bound g hg
  rw [hn,pow_zero] at hv
  exact (Nat.cast_le.mpr (card_le_card ht)).trans
    (hv.trans (Real.one_le_rpow (prime_one p).le ha.le))

def emptyCost (D : Type*) [Fintype D] := Cut.geometric (Fintype.card D) * Inputs.cap D

theorem empty_card {D W : Type*} [Fintype D] [DecidableEq D] [IsEmpty W] [Fintype W]
    (a : (D → ℤ) →+ (W → ZMod p)) (g : Widths D) (t : ℝ)
    (hd : ∀ U, IsZLattice ℝ (g.lattice U) → g.score U a t ≤ Inputs.cap D) :
    (g.grid.card:ℝ) ≤ emptyCost D := by
  obtain ⟨V,hV,h⟩ := g.phi_le a 0 (t := 0) le_rfl zero_le_one
  have h₁ : (g.grid.card:ℝ) ≤ phi g.grid a 0 := by
    have he : slice g.grid a ⊤ 0 = g.grid := by simp [slice]
    simpa [he,Lattice.charge] using slice_le g.grid a 0 ⊤ 0
  have he : g.score V a 0 = g.score V a t := by
    have ht : g.direction V a = ⊥ := AddSubgroup.eq_bot_of_subsingleton _
    simp [Widths.score,ht,Lattice.charge]
  rw [phi_translate,he] at h
  exact h₁.trans (h.trans (mul_le_mul
    (Cut.geometric_bounds (V.finrank_le.trans_eq finrank_euclideanSpace)).2
    (hd V hV) (g.score_pos V a t).le (zero_le_one.trans (Cut.one_le_geometric _))))

include L in
theorem no_rows [IsEmpty ι] (ha : 0 < α) : Uniform D F θ K α := by
  have hn (i) : 0 ≤ emptyCost (D i) := by
    unfold emptyCost Inputs.cap
    have h₁ := zero_le_one.trans (Cut.one_le_geometric (Fintype.card (D i)))
    have h₂ := zero_le_one.trans (Cut.threshold_one (Fintype.card (D i)) (Fintype.card (D i)))
    positivity
  have h₀ := prod_nonneg (s := univ) fun i _ => hn i
  refine ⟨∏ i, emptyCost (D i),h₀,?_⟩
  intro p hp a R _ g _ hd s T ht _
  refine (Nat.cast_le.mpr (card_le_card ht)).trans (le_trans ?_
    (le_mul_of_one_le_right h₀ (Real.one_le_rpow (prime_one p).le ha.le)))
  rw [productGrid,Fintype.card_piFinset,Nat.cast_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro j _
  have : IsEmpty (W j) := ⟨fun x => by obtain ⟨i,_⟩ := L.all.2 ⟨j,x⟩; exact isEmptyElim i⟩
  exact empty_card (a j) (g j) (θ j) (hd j)

end Layout

end BeyondBox.BaseCase
