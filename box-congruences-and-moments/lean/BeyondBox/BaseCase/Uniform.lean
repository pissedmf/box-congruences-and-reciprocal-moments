module

public import BeyondBox.BaseCase.Exclusion

/-!
# Uniformity in the prime and in the affine measurements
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

def Uniform (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (F : Family W) (θ : J → ℝ) (K : ℕ) (α : ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : ℕ) [Fact p.Prime] (a : Maps D W p) R, F p R →
    Normalized a θ (R K) (A * (p:ℝ)^α)

omit [Fact p.Prime] in
theorem volume_bound (g : ∀ j, Widths (D j)) (hw : ∀ j i, (g j).side i ≤ p) :
    ((productGrid g).card:ℝ) ≤ (p:ℝ)^Fintype.card (Σ j, D j) := by
  rw [productGrid,Fintype.card_piFinset,Nat.cast_prod,Fintype.card_sigma,
    ← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
  intro j _
  rw [Widths.grid_sites,sites_card,BoxMoments.volume,vol,← card_univ,← prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => Nat.cast_le.mpr (hw j i))

structure Example (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (F : Family W) (θ : J → ℝ) (K : ℕ) (α : ℝ) (i : ℕ) where
  p : ℕ
  [prime : Fact p.Prime]
  g : ∀ j, Widths (D j)
  hw : ∀ j d, (g j).side d ≤ p
  a : Maps D W p
  small : ∀ j U, IsZLattice ℝ ((g j).lattice U) →
    (g j).score U (a j) (θ j) ≤ Inputs.cap (D j)
  b : Values W p
  R : ℕ → Values W p → Prop
  member : F p R
  E : Finset (Digits D)
  contained : E ⊆ productGrid g
  accepted : ∀ x ∈ E, R K (observe a b x)
  many : (i + (i:ℝ)^Fintype.card (Σ j, D j)) * (p:ℝ)^α < E.card

attribute [instance] Example.prime

omit [∀ j, Fintype (W j)] in
theorem fail (h : ¬Uniform D F θ K α) (i : ℕ) : Nonempty (Example D F θ K α i) := by
  unfold Uniform Normalized at h
  push Not at h
  obtain ⟨p,hp,a,R,hr,g,hw,hd,b,T,ht,he,hm⟩ :=
    h (i + (i:ℝ)^Fintype.card (Σ j, D j)) (by positivity)
  exact ⟨⟨p,g,hw,a,hd,b,R,hr,T,ht,he,hm⟩⟩

omit [∀ j, Fintype (W j)] in
theorem Example.growth {i : ℕ} (T : Example D F θ K α i) (ha : 0 < α) : i ≤ T.p := by
  by_contra! h
  have hp : 1 ≤ (T.p:ℝ) := (prime_one _).le
  have h₀ : 1 ≤ (T.p:ℝ)^α := Real.one_le_rpow hp ha.le
  have h₁ := (Nat.cast_le.mpr (card_le_card T.contained)).trans (volume_bound T.g T.hw)
  have h₂ : (T.p:ℝ)^Fintype.card (Σ j, D j) ≤ (i:ℝ)^Fintype.card (Σ j, D j) := by gcongr
  exact T.many.not_ge (h₁.trans (h₂.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) h₀))))

end Layout

end BeyondBox.BaseCase
