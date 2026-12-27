module

public import BeyondBox.GranvilleTwists.Local
public import BeyondBox.GranvilleTwists.Lattice
public import BeyondBox.RadicalBound.Base

/-!
# Truncated boundary counts for a quadratic ordering cover
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.RadicalBound
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- At an unramified prime, a nonzero contact with the branch
divisor of a double cover has even order. Ramified contacts cost at
most one additional logarithm each. -/
theorem ramification {m : ℕ} (hm : m ≠ 0) (s : Finset ℕ) (v : ℕ → ℕ)
    (hpos : ∀ p ∈ s, 0 < p ∧ 0 < v p)
    (heven : ∀ p ∈ s, p ∉ m.primeFactors → Even (v p)) :
    2 * (∑ p ∈ s, log (p:ℝ)) ≤
      (∑ p ∈ s, (v p:ℝ) * log (p:ℝ)) + log (m:ℝ) := by
  have hsum : (∑ p ∈ s, if p ∈ m.primeFactors then log (p:ℝ) else 0) ≤ log (m:ℝ) := by
    rw [← sum_filter]
    refine le_trans (b := ∑ p ∈ m.primeFactors, log (p:ℝ)) ?_ ?_
    · exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        fun p hp _ ↦ log_nonneg (by exact_mod_cast Nat.pos_of_mem_primeFactors hp)
    · rw [← log_radical]
      exact log_le_log (by exact_mod_cast Nat.radical_pos _)
        (by exact_mod_cast Nat.radical_le_self_iff.mpr hm)
  refine le_trans ?_ (add_le_add_right hsum _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hp₀,hv⟩ := hpos p hp
  have hl : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast hp₀)
  by_cases hr : p ∈ m.primeFactors
  · rw [ite_eq_left hr]
    have h₁ : (1:ℝ) ≤ v p := by exact_mod_cast hv
    linarith only [mul_le_mul_of_nonneg_right h₁ hl]
  · rw [ite_eq_right hr, add_zero]
    obtain ⟨r,hr⟩ := heven p hp hr
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ v p by omega)) hl

/-- Height data on either the symmetric square or a normalized
exceptional curve. The ample class used here is `2K + B`. Fixed
model errors and omitted places are included in the two comparisons. -/
structure BranchHeights {A : Type*} (D : A → ℤ) (U : Set A) where
  contacts : A → Finset ℕ
  ord : A → ℕ → ℕ
  positive : ∀ x ∈ U, ∀ p ∈ contacts x, 0 < p ∧ 0 < ord x p
  equation : ∀ x ∈ U, ∀ p ∈ contacts x, LocalEquation (D x) p (ord x p)
  canonical : A → ℝ
  boundary : A → ℝ
  ample : A → ℝ
  pay : ∃ C : ℝ, ∀ x ∈ U,
    (∑ p ∈ contacts x, (ord x p:ℝ) * log (p:ℝ)) ≤ boundary x + C
  compare : ∃ C : ℝ, ∀ x ∈ U, ample x ≤ 2*canonical x + boundary x + C

variable {A : Type*} {D : A → ℤ} {U : Set A}

def LogVojta (H : BranchHeights D U) (proper : Set A → Prop) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ E : Set A, proper E ∧ ∃ C : ℝ, ∀ x ∈ U \ E,
    H.canonical x + H.boundary x ≤
      (∑ p ∈ H.contacts x, log (p:ℝ)) + (ε:ℝ)*H.ample x + C

theorem BranchHeights.bounded (H : BranchHeights D U) (hD : ∀ x, D x ≠ 0)
    {proper : Set A → Prop} (V : LogVojta H proper) :
    ∃ E : Set A, proper E ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ x ∈ U \ E, boundedBy X (D x) → H.ample x ≤ K*(1+log X) := by
  obtain ⟨C,hC⟩ := H.pay
  obtain ⟨B,hB⟩ := H.compare
  obtain ⟨E,hE,A₀,hV⟩ := V (1/4) (by norm_num)
  let K := max 2 (2*(C+B+2*A₀))
  have hk : 2 ≤ K := le_max_left _ _
  have hk' : 2*(C+B+2*A₀) ≤ K := le_max_right _ _
  refine ⟨E,hE,K,by linarith,?_⟩
  intro X hX x hx hd
  have hm := discrim_pos (hD x)
  have h₁ := ramification hm.ne' (H.contacts x) (H.ord x)
    (H.positive x hx.1) (fun p hp ↦ (H.equation x hx.1 p hp).parity (hD x))
  have h₂ := log_le_log (by exact_mod_cast hm : 0 < (discrim (D x):ℝ)) hd
  have h₃ := hV x hx
  push_cast at h₃
  linarith only [h₁,h₂,h₃,hB x hx.1,hC x hx.1,hk',
    mul_le_mul_of_nonneg_right hk (log_nonneg hX)]

def Lattice.restrict (W : Lattice U) {V : Set A} (h : V ⊆ U) : Lattice V where
  rank := W.rank
  torsion := W.torsion
  tpos := W.tpos
  e := W.e
  injective := W.injective.mono h
  height := W.height
  L := W.L
  one := W.one
  coord x hx := W.coord x (h hx)

/-- Once the Picard map is injective on the locus under consideration,
the ample-height bound controls the number of points. -/
theorem BranchHeights.mordell_weil (H : BranchHeights D U) (hD : ∀ x, D x ≠ 0)
    {proper : Set A → Prop} (V : LogVojta H proper) (W : Lattice U)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, W.height x ≤ C*(1+H.ample x)) :
    ∃ E : Set A, proper E ∧ CountBound logRate (fun X x ↦ boundedBy X (D x)) (U \ E) := by
  obtain ⟨E,hE,K,hK,h⟩ := H.bounded hD V
  obtain ⟨C,hC,hw⟩ := hc
  refine ⟨E,hE,(W.restrict Set.sdiff_subset).count (show 0 ≤ C*(1+K) by positivity) ?_⟩
  intro X hX x hx hd
  refine (hw x hx.1).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [add_mul,one_mul]
  exact add_le_add (le_add_of_nonneg_right (log_nonneg hX)) (h X hX x hx hd)

end BeyondBox.GranvilleTwists
