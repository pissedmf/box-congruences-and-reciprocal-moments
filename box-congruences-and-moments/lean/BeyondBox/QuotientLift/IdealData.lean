module

public import BeyondBox.QuotientLift.Assembly
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Local data of a single quintic and its principal ideal
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open NumberField IsDedekindDomain

/-- Nonzero ideals in a number field are uniquely determined by their local
multiplicities. -/
lemma ideal_ext {K : Type*} [Field K] [NumberField K] {I J : Ideal (𝓞 K)}
    (hi : I ≠ 0) (hj : J ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), multiplicity v.asIdeal I = multiplicity v.asIdeal J) :
    I = J := by
  have he : (fun v : HeightOneSpectrum (𝓞 K) ↦ v.maxPowDividing I) =
      (fun v ↦ v.maxPowDividing J) := by
    funext v
    exact congrArg (v.asIdeal ^ ·) (h v)
  rw [← Ideal.finprod_heightOneSpectrum_factorization hi, he,
    Ideal.finprod_heightOneSpectrum_factorization hj]

lemma valuation_pos {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)} (hi : I ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) : 0 < multiplicity v.asIdeal I ↔ v.asIdeal ∣ I := by
  constructor
  · intro h
    exact dvd_trans (dvd_pow_self _ h.ne') (pow_multiplicity_dvd _ _)
  · exact fun h ↦ multiplicity_pos_of_dvd h (FiniteMultiplicity.of_prime_left v.prime hi)

lemma valuation_le_one {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)}
    (v : HeightOneSpectrum (𝓞 K)) (h : ¬ v.asIdeal^2 ∣ I) : multiplicity v.asIdeal I ≤ 1 := by
  by_contra! hh
  exact h (dvd_trans (pow_dvd_pow _ hh) (pow_multiplicity_dvd _ _))

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J} [TopologicalSpace Γ]
variable {K : U → Type} [∀ u, Field (K u)] [∀ u, NumberField (K u)]

/-- The local data independent of the variable quintic. A test prime
supplies simultaneous Frobenius elements on all stabilizer fields. At
ordinary primes we only use inclusion in a conjugate inertia group. -/
structure Places (C : D.Chart q U) (L : Arithmetic D.π q)
    (K : U → Type) [∀ u, Field (K u)] [∀ u, NumberField (K u)] where
  bad : ∀ u, Finset (HeightOneSpectrum (𝓞 (K u)))
  ord : ∀ u, HeightOneSpectrum (𝓞 (K u)) → ℕ
  inertia : ∀ u, HeightOneSpectrum (𝓞 (K u)) → Subgroup (C.stabilizer u)
  frob : U → ℕ → ∀ i, C.stabilizer (C.index i)
  split : ∀ u, ∀ n : ℕ, n = 3 ∨ n = 5 → ∃ s : Γ, q s = 1 ∧
    ∀ i, IsConj (⟨C.back s i,C.back_mem s i⟩ : C.stabilizer (C.index i)) (frob u n i)
  above : ∀ p : ℕ, p.Prime → p ∉ L.bad → ∀ i,
    ∃ v : HeightOneSpectrum (𝓞 (K (C.index i))), v ∉ bad (C.index i) ∧
      p ∣ Ideal.absNorm v.asIdeal ∧ ∀ s ∈ L.inertia p, ∃ t ∈ inertia (C.index i) v,
        IsConj (⟨C.back s i,C.back_mem s i⟩ : C.stabilizer (C.index i)) t

variable {C : D.Chart q U} {L : Arithmetic D.π q}

namespace Places

variable (T : Places C L K)

/-- The local requirements on one root action, at a single admissible
ideal. They do not involve the lifts to G or other chosen ideals. -/
structure Action (u : U) (a : Ideal (𝓞 (K u))) where
  nz : a ≠ 0
  fixed : ∀ v ∈ T.bad u, multiplicity v.asIdeal a = T.ord u v
  clean : ∀ v, v ∉ T.bad u → ¬ v.asIdeal ^ 2 ∣ a
  ρ : C.stabilizer u →* FivePerm
  sign : ∀ s, Perm.sign (ρ s) = D.χ (q s) (C.base u)
  cont : OpenKernel ρ
  ram : ∀ v, v ∉ T.bad u →
    (v.asIdeal ∣ a ↔ ∃ s ∈ T.inertia u v, ρ s ≠ 1)
  two : ∀ v, v ∉ T.bad u → ∀ s ∈ T.inertia u v, ρ s ^ 2 = 1
  test : ∀ j, ∀ n : ℕ, n = 3 ∨ n = 5 → ∀ i, ∀ h : C.index i = u,
    orderOf (ρ (h ▸ T.frob j n i)) = if i = C.base j then n else 1

def admissible (u : U) (a : Ideal (𝓞 (K u))) := Nonempty (T.Action u a)

abbrev Choice (u : U) := {a : Ideal (𝓞 (K u)) // T.admissible u a}

def choose (u : U) (x : T.Choice u) : T.Action u x.val := Classical.choice x.property

end Places
end BeyondBox.QuotientLift
