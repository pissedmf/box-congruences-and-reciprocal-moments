module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Codimension of inverse images of coordinate subspaces under flat maps
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.PowerJets

variable {σ R S : Type} [CommRing R] [CommRing S]

/-- Codimension at least `m` is tested on every prime of the underlying locus. -/
def Codim (Z : Set (PrimeSpectrum R)) (m : ℕ) : Prop :=
  ∀ p ∈ Z, (m : ℕ∞) ≤ p.asIdeal.height

theorem Codim.iUnion {B : Type} {Z : B → Set (PrimeSpectrum R)} {m : ℕ}
    (h : ∀ b, Codim (Z b) m) : Codim (⋃ b, Z b) m := by
  intro p hp
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hp
  exact h b p hb

variable (k : Type) [Field k]

/-- The coordinate ideal of the subspace cut out by the variables in `s`. -/
def axes (s : Finset σ) : Ideal (MvPolynomial σ k) :=
  Ideal.span (X '' (↑s : Set σ))

private theorem axes_prime (s : Finset σ) : (axes k s).IsPrime :=
  span_X_image_isPrime _

private theorem variable_mem (s : Finset σ) (i : σ) : X i ∈ axes k s ↔ i ∈ s := by
  constructor
  · intro h
    rw [axes, span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker] at h
    by_contra hi
    simp [hi, X_ne_zero] at h
  · intro hi
    exact Ideal.subset_span ⟨i,hi,rfl⟩

/-- A chain of coordinate primes suffices for the lower bound. -/
theorem axes_height (s : Finset σ) : (s.card : ℕ∞) ≤ (axes k s).height := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : axes k s < axes k (insert i s) := by
      refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono ?_)) ?_
      · exact fun j hj => mem_insert_of_mem (show j ∈ s from hj)
      · intro e
        exact hi ((variable_mem k s i).mp (e ((variable_mem k _ i).mpr (mem_insert_self ..))))
    have hs := axes_prime k s
    have hsi := axes_prime k (insert i s)
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime h)

variable [IsNoetherianRing S] [Finite σ]

theorem flat_height (g : MvPolynomial σ k →+* S)
    (flat : letI := g.toAlgebra; Module.Flat (MvPolynomial σ k) S)
    (s : Finset σ) (p : PrimeSpectrum S) (h : ∀ i ∈ s, g (X i) ∈ p.asIdeal) :
    (s.card : ℕ∞) ≤ p.asIdeal.height := by
  let alg := g.toAlgebra
  have flat' : Module.Flat (MvPolynomial σ k) S := flat
  have hle : axes k s ≤ p.asIdeal.under (MvPolynomial σ k) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  refine (axes_height k s).trans ((Ideal.height_mono hle).trans ?_)
  have over := p.asIdeal.over_under (A := MvPolynomial σ k)
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (p.asIdeal.under (MvPolynomial σ k)) p.asIdeal]
  exact le_self_add

end BeyondBox.PowerJets
