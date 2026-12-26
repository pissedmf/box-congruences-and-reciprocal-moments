module

public import BeyondBox.Sparse.Period
public import BeyondBox.Sparse.Scalar

/-!
# Removing the determinant restriction in independent measured blocks

The property of the measured outputs may include both equations and the
absence of a short path. Choosing one common terminal shape for every
translate lets us keep the loss multiplicative across different blocks.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox

theorem Covers.blocks {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*}
    [∀ i, AddCommGroup (D i)] {A B C : ∀ i, Finset (D i)}
    (h : ∀ i, Covers (A i) (B i) (C i)) :
    Covers (Fintype.piFinset A) (Fintype.piFinset B) (Fintype.piFinset C) := by
  intro x hx
  choose c hc hs using fun i => h i (x i) (Fintype.mem_piFinset.mp hx i)
  exact ⟨c,Fintype.mem_piFinset.mpr hc,Fintype.mem_piFinset.mpr hs⟩

namespace Sparse

def power (n : ℕ) := (Cut.power_exists n n).choose

theorem power_ok (n : ℕ) : 2 * Cut.overhead n * Cut.ratio (Cut.depth n n) ^ power n ≤ 1 :=
  (Cut.power_exists n n).choose_spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

abbrev Digits (D : ι → Type*) := ∀ i, D i → ℤ
abbrev Values (K : ι → Type*) (p : ℕ) := ∀ i, K i → ZMod p
abbrev Maps (D K : ι → Type*) (p : ℕ) := ∀ i, (D i → ℤ) →+ (K i → ZMod p)

def productGrid (h : ∀ i, Widths (D i)) :=
  Fintype.piFinset fun i => (h i).grid

def observe (a : Maps D K p) (b : Values K p) (x : Digits D) : Values K p :=
  fun i => a i (x i) + b i

/-- The exact dependence on normalized grids in the prime-loss step.
This hypothesis still requires proof for the particular path test. -/
def Normalized (a : Maps D K p) (θ : ι → ℝ) (R : Values K p → Prop) (B : ℝ) : Prop :=
  ∀ (g : ∀ i, Widths (D i)),
    (∀ i j, (g i).side j ≤ p) →
    (∀ i U, IsZLattice ℝ ((g i).lattice U) →
      let n := Fintype.card (D i)
      (g i).score U (a i) (θ i) ≤ Cut.geometric n * Cut.threshold n n) →
    ∀ (b : Values K p) (F : Finset (Digits D)), F ⊆ productGrid g →
      (∀ x ∈ F, R (observe a b x)) → (F.card : ℝ) ≤ B

/-- Exact transfer with all translated measurements using the same matrices. -/
theorem blocks {a : Maps D K p} {θ : ι → ℝ} {R : Values K p → Prop} {B : ℝ}
    (ht : ∀ i, 0 ≤ θ i) (hb : 0 ≤ B) (h : Normalized a θ R B)
    (s : ∀ i, Widths (D i)) (b : Values K p) (E : Finset (Digits D))
    (he : E ⊆ productGrid s) (hr : ∀ x ∈ E, R (observe a b x)) :
    (E.card : ℝ) ≤ B * ∏ i, (let n := Fintype.card (D i)
      Widths.loss n (power n) (phi (s i).grid (a i) (θ i))) := by
  choose g C _hs hc hl hw hd using fun i =>
    (s i).bounded_cover (a i) (ht i) (power_ok _)
  have hcov := Covers.blocks hc
  have hc' : (E.card : ℝ) ≤ (Fintype.piFinset C).card * B := by
    refine hcov.bound E he ?_
    intro c _ F hf hfe
    refine h g hw hd (observe a b c) F hf fun x hx => ?_
    have hh := hr (x+c) (hfe x hx)
    have hh' : observe a b (x+c) = observe a (observe a b c) x := by
      funext i
      simp only [observe,Pi.add_apply,map_add,add_assoc]
    rwa [← hh']
  rw [Fintype.card_piFinset, Nat.cast_prod, mul_comm] at hc'
  exact hc'.trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hl i) hb)

end Sparse

end BeyondBox
