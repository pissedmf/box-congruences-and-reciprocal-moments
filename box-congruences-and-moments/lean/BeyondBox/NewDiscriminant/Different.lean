module

public import BeyondBox.NewDiscriminant.Inertia
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Ideal.Int

/-!
# The local discriminant exponent from prime ideal factorization
-/

@[expose] public section

noncomputable section

open NumberField UniqueFactorizationMonoid Finset
open scoped Classical

namespace BeyondBox.NewDiscriminant.Different

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]

/-- The primes of the ring of integers of K over the rational prime p. -/
abbrev Above := ↥((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))

private theorem prime_norm {P : Ideal (𝓞 K)} (hP : Prime P) :
    P.absNorm.factorization p = ∑ q : Above K p, q.val.inertiaDeg ℤ * factorization P q.val := by
  have hi := Ideal.isPrime_of_prime hP
  have hw (q : Above K p) : factorization P q.val = if q.val = P then 1 else 0 := by
    rw [factorization_eq_count,normalizedFactors_irreducible hP.irreducible,normalize_eq,
      Multiset.count_singleton]
  by_cases h : P.LiesOver (Ideal.span {(p : ℤ)})
  · let y : Above K p := ⟨P,hi,h⟩
    rw [sum_eq_single y]
    · rw [hw,ite_eq_left (show y.val = P from rfl),mul_one,← Ideal.pow_inertiaDeg p P,
        hp.out.factorization_pow,Finsupp.single_eq_same]
    · intro q _ hq
      rw [hw,ite_eq_right (fun he => hq (Subtype.ext he)),mul_zero]
    exact fun hout => False.elim (hout (mem_univ _))
  · have hn : ¬ p ∣ P.absNorm := by
      intro hd
      obtain ⟨Q,hQ,he,hdv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp.out P hd
      have hPQ := (hi.isMaximal hP.ne_zero).eq_of_le hQ.ne_top (Ideal.dvd_iff_le.mp hdv)
      exact h ⟨he.symm.trans (congrArg (fun I : Ideal (𝓞 K) => I.under ℤ) hPQ.symm)⟩
    rw [Nat.factorization_eq_zero_of_not_dvd hn]
    symm
    refine sum_eq_zero fun q _ => ?_
    have hne : q.val ≠ P := fun he => h (he ▸ q.property.2)
    rw [hw,ite_eq_right hne,mul_zero]

/-- For an arbitrary ideal, the valuation of its norm is the sum of
the valuations at primes above p weighted by the residue degrees. -/
theorem exponent (I : Ideal (𝓞 K)) :
    I.absNorm.factorization p = ∑ q : Above K p, q.val.inertiaDeg ℤ * factorization I q.val := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ I hI =>
    obtain rfl : I = ⊤ := by simpa using hI
    rw [← Ideal.one_eq_top]
    simp
  | h₃ I P hI hP ih =>
    have hn (J : Ideal (𝓞 K)) (h : J ≠ 0) : J.absNorm ≠ 0 :=
      mt Ideal.absNorm_eq_zero_iff.mp h
    rw [map_mul,Nat.factorization_mul (hn _ hP.ne_zero) (hn _ hI),
      add_apply,prime_norm K p hP,ih,factorization_mul hP.ne_zero hI,← sum_add_distrib]
    exact sum_congr rfl fun q _ => by rw [add_apply,mul_add]

/-- Hence the local discriminant exponent uses precisely the prime ideal
multiplicities of the different. -/
theorem discriminant :
    (NumberField.discr K).natAbs.factorization p =
      ∑ q : Above K p, q.val.inertiaDeg ℤ * factorization (differentIdeal ℤ (𝓞 K)) q.val := by
  rw [← NumberField.absNorm_differentIdeal K (𝓞 K)]
  exact exponent K p _

/-- Only the local different theorem and the number of inertia orbits
remain to be supplied. The total degree, positivity, norm and the
discriminant identity are derived from the number field. -/
def tame (cycles : ℕ)
    (hcycles : cycles = ∑ q : Above K p, q.val.inertiaDeg ℤ)
    (ht : ∀ q : Above K p, factorization (differentIdeal ℤ (𝓞 K)) q.val =
      q.val.ramificationIdx ℤ - 1) :
    TameDegrees ((NumberField.discr K).natAbs.factorization p) (Module.finrank ℚ K - cycles) :=
  let a := (Fintype.equivFin (Above K p)).symm
  { size := Fintype.card (Above K p)
    e := fun i => (a i).val.ramificationIdx ℤ
    f := fun i => (a i).val.inertiaDeg ℤ
    positive := by
      intro i
      have hi : (a i).val.IsPrime := (a i).property.1
      exact Ideal.ramificationIdx_pos ℤ (a i).val
    orbits := by
      have hs := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
      rw [RingOfIntegers.rank] at hs
      rw [← hs,hcycles]
      congr 1
      · refine Eq.trans (a.sum_comp (fun q => q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ)).symm ?_
        exact sum_congr rfl fun _ _ => mul_comm _ _
      exact (a.sum_comp (fun q => q.val.inertiaDeg ℤ)).symm
    norm := by
      rw [discriminant]
      simp_rw [ht]
      exact (a.sum_comp (fun q => q.val.inertiaDeg ℤ * (q.val.ramificationIdx ℤ - 1))).symm }

/-- Equality of the two actual local invariants at a tame prime. -/
theorem value (cycles : ℕ)
    (hcycles : cycles = ∑ q : Above K p, q.val.inertiaDeg ℤ)
    (ht : ∀ q : Above K p, factorization (differentIdeal ℤ (𝓞 K)) q.val =
      q.val.ramificationIdx ℤ - 1) :
    (NumberField.discr K).natAbs.factorization p = Module.finrank ℚ K - cycles :=
  (tame K p cycles hcycles ht).value

end BeyondBox.NewDiscriminant.Different
