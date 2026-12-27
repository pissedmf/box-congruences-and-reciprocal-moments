module

public import BeyondBox.FieldProducts.Signed
public import BeyondBox.FieldProducts.QuadraticInertia
public import BeyondBox.FieldProducts.Joint
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Absolute inertia, complex conjugation and quadratic characters
-/

@[expose] public section

noncomputable section

open NumberField IntermediateField Function
open scoped Classical

namespace BeyondBox.FieldProducts


/-- Standard local inputs. Chosen absolute inertia restricts to inertia in
finite Galois extensions. All primes above the same rational prime are
conjugate. At odd primes, an inertia image of exponent two is tame and cyclic. -/
structure LocalTheory where
  I : ℕ → Subgroup Absolute
  above : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    ∀ p : ℕ, p.Prime → ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p : 𝓞 E) ∈ P ∧
      (I p).map (res E) = P.inertia Gal(E/ℚ)
  covers : ∀ (L : Inside) [FiniteDimensional ℚ L] [IsGalois ℚ L], ∀ p : ℕ, p.Prime →
    ∀ P : Ideal (𝓞 L), P.IsPrime → (p : 𝓞 L) ∈ P → ∀ σ ∈ P.inertia Gal(L/ℚ),
    ∃ g : Absolute, ∃ τ ∈ I p, AlgEquiv.restrictNormalHom L (g * τ * g⁻¹) = σ
  tame : ∀ (H : Type) [Group H] [Finite H] (θ : Absolute →* H),
    ∀ (L : Inside), FiniteDimensional ℚ L → L.fixingSubgroup ≤ θ.ker →
    ∀ p : ℕ, p.Prime → p ≠ 2 → (∀ γ ∈ I p, θ γ ^ 2 = 1) → IsCyclic ((I p).map θ)

/-- Use all complex conjugations at once. -/
def arch : Subgroup Absolute :=
  Subgroup.closure {γ | ∃ φ : Closure →+* ℂ, ∀ x, φ (γ x) = star (φ x)}

abbrev C2 := Multiplicative (ZMod 2)

theorem card_C2 : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem C2_sq (x : C2) : x ^ 2 = 1 := by
  have h : x ^ Nat.card C2 = 1 := pow_card_eq_one'
  rw [card_C2] at h
  exact h

def quadEquiv (E : Type) [Field E] [CharZero E] [Algebra.IsQuadraticExtension ℚ E] :
    Gal(E/ℚ) ≃* C2 :=
  mulEquivOfPrimeCardEq
    ((IsGalois.card_aut_eq_finrank ℚ E).trans (Algebra.IsQuadraticExtension.finrank_eq_two ℚ E))
    card_C2

/-- The character of the signed quadratic field. It is extended by the
trivial character outside the domain of the count. -/
def character (positive : Bool) (N : ℕ) : Absolute →* C2 :=
  if h : 2 ≤ N ∧ Squarefree N then
    let : Fact (¬ IsSquare ((signed positive N : ℤ) : ℚ)) :=
      ⟨signed_not_square positive h.1 h.2⟩
    (quadEquiv (Quad (signed positive N))).toMonoidHom.comp (res (Quad (signed positive N)))
  else 1

theorem character_ker (positive : Bool) {N : ℕ} (hn : 2 ≤ N) (hs : Squarefree N) :
    let : Fact (¬ IsSquare ((signed positive N : ℤ) : ℚ)) :=
      ⟨signed_not_square positive hn hs⟩
    (character positive N).ker = (inside (Quad (signed positive N))).fixingSubgroup := by
  let : Fact (¬ IsSquare ((signed positive N : ℤ) : ℚ)) :=
    ⟨signed_not_square positive hn hs⟩
  let K := Quad (signed positive N)
  change (character positive N).ker = (inside K).fixingSubgroup
  rw [← res_ker K, character, dite_eq_left ⟨hn, hs⟩]
  ext γ
  change quadEquiv K (res K γ) = 1 ↔ res K γ = 1
  exact ⟨fun h ↦ (quadEquiv K).injective (h.trans (map_one _).symm),
    fun h ↦ by rw [h, map_one]⟩

theorem character_ramified (v : LocalTheory) (positive : Bool)
    {N : ℕ} (hn : 2 ≤ N) (hs : Squarefree N) {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) :
    ∃ γ ∈ v.I p, character positive N γ ≠ 1 := by
  let : Fact (¬ IsSquare ((signed positive N : ℤ) : ℚ)) :=
    ⟨signed_not_square positive hn hs⟩
  let K := Quad (signed positive N)
  obtain ⟨P, hP, hpP, hi⟩ := v.above K p hp
  have hd : (N : ℤ) ∣ discr K := by
    have h : (N : ℤ) ∣ signed positive N := by cases positive <;> simp [signed]
    rw [quad_discr (signed_sqfree positive hs)]
    unfold quadD
    split
    · exact h
    · exact dvd_mul_of_dvd_right h _
  have hm : ((discr K : ℤ) : 𝓞 K) ∈ P := by
    obtain ⟨a, ha⟩ := (show (p : ℤ) ∣ N by exact_mod_cast hdiv).trans hd
    rw [ha, Int.cast_mul, Int.cast_natCast]
    exact P.mul_mem_right _ hpP
  let y : C2 := Multiplicative.ofAdd 1
  have hy : (quadEquiv K).symm y ∈ (v.I p).map (res K) := by
    rw [hi, quadratic_inertia K P hP hm]
    exact Subgroup.mem_top _
  obtain ⟨γ, hγ, he⟩ := hy
  refine ⟨γ, hγ, ?_⟩
  rw [character, dite_eq_left ⟨hn, hs⟩]
  change quadEquiv K (res K γ) ≠ 1
  rw [he, MulEquiv.apply_symm_apply]
  decide

end BeyondBox.FieldProducts
