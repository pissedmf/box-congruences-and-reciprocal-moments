module

public import BeyondBox.SquareAlgebra.Model
public import BeyondBox.SquareAlgebra.Regular
public import BeyondBox.SquareAlgebra.HeightLower
public import BoxMoments.Sections.Metric
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Archimedean and finite-place comparisons on primitive tuples
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open BoxMoments.Sections Icosahedron Filter Real

/-- The arithmetic inputs for the local height comparisons. -/
structure IntegralBox (ok : ℝ → Triple → Prop) : Prop where
  pos : ∀ H x, ok H x → 0 < x.1
  primitive : ∀ H x, ok H x → IsCoprime x.1 x.2.1
  lower : ∀ H x, ok H x → 7000 * H^9 ≤ ((-R x.1 x.2.1 x.2.2 : ℤ) : ℝ)
  smooth : ∀ H x, ok H x → ∀ p : ℕ, p.Prime → Hits x p → ¬ (p : ℤ) ∣ x.1 * J x.1 x.2.1

variable {s : ℕ}

def GoodReduction (x : Triple) (p : ℕ) : Prop :=
  ∀ [_h : Fact p.Prime], Regular (x.1 : ZMod p)
    (2 * (x.2.1 : ZMod p) + 15*x.1) ((x.2.2 : ZMod p)+90*(x.1 : ZMod p)^3)

theorem IntegralBox.regular {ok : ℝ → Triple → Prop} (h : IntegralBox ok)
    {H : ℝ} {x : Triple} (hx : ok H x) {p : ℕ} (hp : 5 ≤ p) :
    GoodReduction x p := by
  intro hpr
  exact regular_mod hp (h.primitive _ _ hx) (h.smooth _ _ hx p hpr.out)

theorem bounded_pole {x : Fin s → Triple} {f : Frame}
    (S : Finset ℕ) (B : ℕ → ℝ) {c : ℝ} (hinf : f.1 ≤ c)
    (hbad : ∀ p ∈ S, f.2 p ≤ B p)
    (hsmall : ∀ p ∉ S, 5 ≤ p)
    (hgood : ∀ p ∉ S, (∀ i, GoodReduction (x i) p) → f.2 p = 0)
    (hred : ∀ p : ℕ, 5 ≤ p → ∀ i, GoodReduction (x i) p) :
    total f ≤ c + ∑ p ∈ S, B p := by
  have hs : f.2.support ⊆ S := by
    intro p hp
    by_contra h
    exact (Finsupp.mem_support_iff.mp hp) (hgood p h (hred p (hsmall p h)))
  rw [total_formula _ _ hs]
  exact add_le_add hinf (sum_le_sum hbad)

/-- A finite set of bad primes is absorbed once into the constant. -/
theorem truncated_support {x : Fin s → Triple} {f : Frame}
    (S : Finset ℕ) {c : ℝ} (hinf : f.1 ≤ c)
    (h : ∀ p ∈ f.2.support, p.Prime ∧ f.2 p ≤ log (p : ℝ) ∧
      (p ∈ S ∨ ∃ i, Hits (x i) p)) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ ∃ i, Hits (x i) p) ∧
      total f ≤ (∑ p ∈ T, log p) + (c + ∑ p ∈ S, |log p|) := by
  refine ⟨f.2.support \ S, ?_, ?_⟩
  · intro p hp
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
    exact ⟨(h p hs).1, (h p hs).2.2.resolve_left hn⟩
  rw [total_formula f _ (Subset.refl _)]
  have hs : f.2.support ∩ S ⊆ f.2.support := inter_subset_left
  have h₁ : ∑ p ∈ f.2.support \ S, f.2 p ≤ ∑ p ∈ f.2.support \ S, log p :=
    sum_le_sum fun p hp => (h p (mem_sdiff.mp hp).1).2.1
  have h₂ : ∑ p ∈ f.2.support ∩ S, f.2 p ≤ ∑ p ∈ S, |log p| :=
    (sum_le_sum fun p hp => ((h p (hs hp)).2.1).trans (le_abs_self _)).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _)
  have he := sum_inter_add_sum_sdiff f.2.support S (fun p => f.2 p)
  linarith

end BeyondBox.SquareAlgebra
