module

public import BeyondBox.CubicFourier.Signs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# From independent discriminant square classes to simultaneous transitivity
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Polynomial

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

def parity (z : L) (g : Gal(L/K)) : ℤ := if g z = z then 1 else -1

theorem parity_mul {z : L} (hne : -z ≠ z)
    (hs : ∀ g : Gal(L/K), g z = z ∨ g z = -z) (a b : Gal(L/K)) :
    parity z (a*b) = parity z a * parity z b := by
  rcases hs a with ha|ha <;> rcases hs b with hb|hb <;>
    simp [parity, AlgEquiv.mul_apply, hb, ha, hne]

theorem parity_apply {z : L} {g : Gal(L/K)} (h : g z = z ∨ g z = -z) :
    g z = Int.castRingHom L (parity z g) * z := by
  unfold parity
  split_ifs with hh
  · simp [hh]
  · simp [h.resolve_left hh]

variable [IsGalois K L] [FiniteDimensional K L]

theorem parity_free (z : I → L) (δ : I → K)
    (he : ∀ i, algebraMap K L (δ i) = (z i) ^ 2)
    (hs : ∀ i (g : Gal(L/K)), g (z i) = z i ∨ g (z i) = -z i)
    (s : Finset I) (hn : ¬IsSquare (∏ i ∈ s, δ i)) :
    ∃ g : Gal(L/K), (∏ i ∈ s, parity (z i) g) ≠ 1 := by
  by_contra! bad
  have hf (g : Gal(L/K)) : g (∏ i ∈ s, z i) = ∏ i ∈ s, z i := by
    rw [map_prod]
    simp_rw [fun i => parity_apply (hs i g)]
    rw [Finset.prod_mul_distrib, ← map_prod, bad g, map_one, one_mul]
  obtain ⟨x,hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  apply hn
  refine ⟨x, (algebraMap K L).injective ?_⟩
  rw [map_prod, map_mul, hx]
  simp only [he, sq, Finset.prod_mul_distrib]

theorem private_from_discriminants [Fintype I]
    (two : (2 : L) ≠ 0) (ρ : I → Gal(L/K) →* Equiv.Perm (Fin 3))
    (x : I → Fin 3 → L) (inj : ∀ i, Function.Injective (x i))
    (act : ∀ i (g : Gal(L/K)) a, g (x i a) = x i (ρ i g a))
    (δ : I → K) (he : ∀ i, algebraMap K L (δ i) = vand (x i) ^ 2)
    (hn : ∀ s : Finset I, s.Nonempty → ¬IsSquare (∏ i ∈ s, δ i)) :
    PrivateInertia ρ := by
  classical
  let z (i : I) := vand (x i)
  have hne (i : I) : -z i ≠ z i := by
    intro h
    apply mul_ne_zero two (vand_ne (inj i))
    change 2 * z i = 0
    linear_combination -h
  have hz (i : I) (g : Gal(L/K)) :
      g (z i) = vand (x i ∘ ρ i g) := by
    simp only [z, vand, map_mul, map_sub, act, Function.comp_apply]
  have hs (i : I) (g : Gal(L/K)) : g (z i) = z i ∨ g (z i) = -z i := by
    rw [hz]
    exact (sign_cube (ρ i g) (x i)).imp And.left And.left
  intro i
  let v (j : I) : ℤ := if j = i then -1 else 1
  obtain ⟨g,hg⟩ := independent (fun j (a : Gal(L/K)) => parity (z j) a)
    (fun j => parity_mul (hne j) (hs j)) (fun j a => by unfold parity; split <;> simp)
    (fun s h => parity_free z δ he hs s (hn s h)) v (fun j => by unfold v; split <;> simp)
  refine ⟨g ^ 3, fun j hj => ?_, ?_⟩
  · rw [map_pow]
    rcases sign_cube (ρ j g) (x j) with heven|hodd
    · exact heven.2
    have h := hg j
    have ha : g (z j) = -z j := (hz j g).trans hodd.1
    simp [v, hj, parity, ha, hne] at h
  · rw [map_pow]
    rcases sign_cube (ρ i g) (x i) with heven|hodd
    · have h := hg i
      have ha : g (z i) = z i := (hz i g).trans heven.1
      simp [v, parity, ha] at h
    exact hodd.2

omit [IsGalois K L] [FiniteDimensional K L] in
/-- Labelling the three distinct roots gives the permutation representation. -/
theorem cubic_action (x : Fin 3 → L) (inj : Function.Injective x)
    (stable : ∀ (g : Gal(L/K)) a, ∃ b, g (x a) = x b) :
    ∃ ρ : Gal(L/K) →* Equiv.Perm (Fin 3), ∀ g a, g (x a) = x (ρ g a) := by
  choose f hf using stable
  have hfi (g : Gal(L/K)) : Function.Injective (f g) := by
    intro a b h
    apply inj
    apply g.injective
    rw [hf, hf, h]
  let σ (g : Gal(L/K)) := Equiv.ofBijective (f g) (Finite.injective_iff_bijective.mp (hfi g))
  have hσ (g : Gal(L/K)) (a : Fin 3) : g (x a) = x (σ g a) := hf g a
  have h1 : σ 1 = 1 := by
    ext a : 1
    apply inj
    rw [← hσ]
    rfl
  have hm (a b : Gal(L/K)) : σ (a*b) = σ a * σ b := by
    ext c : 1
    apply inj
    rw [Equiv.Perm.mul_apply, ← hσ, ← hσ, ← hσ]
    rfl
  exact ⟨⟨⟨σ,h1⟩,hm⟩, hσ⟩

/-- Simultaneous transitivity, with only irreducibility, square-class
independence and a labelling of the roots in a common Galois extension. -/
theorem simultaneous_roots [Fintype I]
    (two : (2 : L) ≠ 0) (P : I → K[X]) (irr : ∀ i, Irreducible (P i))
    (x : I → Fin 3 → L) (inj : ∀ i, Function.Injective (x i))
    (roots : ∀ i z, aeval z (P i) = 0 ↔ ∃ a, z = x i a)
    (δ : I → K) (he : ∀ i, algebraMap K L (δ i) = vand (x i) ^ 2)
    (hn : ∀ s : Finset I, s.Nonempty → ¬IsSquare (∏ i ∈ s, δ i))
    (a b : I → Fin 3) (s : Finset I) :
    ∃ g : Gal(L/K), ∀ i ∈ s, g (x i (a i)) = x i (b i) := by
  have hr (i : I) (j : Fin 3) : aeval (x i j) (P i) = 0 :=
    (roots i _).mpr ⟨j,rfl⟩
  have stable (i : I) (g : Gal(L/K)) (j : Fin 3) : ∃ k, g (x i j) = x i k := by
    apply (roots i _).mp
    rw [Polynomial.aeval_algHom_apply g, hr, map_zero]
  choose ρ act using fun i => cubic_action (x i) (inj i) (stable i)
  have inertia := private_from_discriminants two ρ x inj act δ he hn
  have trans (i : I) (j k : Fin 3) : ∃ g, ρ i g j = k := by
    have hc : IsConjRoot K (x i k) (x i j) :=
      (minpoly.eq_of_irreducible (irr i) (hr i k)).symm.trans
        (minpoly.eq_of_irreducible (irr i) (hr i j))
    obtain ⟨g,hg⟩ := hc.exists_algEquiv
    exact ⟨g,inj i ((act i g j).symm.trans hg)⟩
  obtain ⟨g,hg⟩ := simultaneous ρ inertia trans a b s
  exact ⟨g,fun i hi => (act i g (a i)).trans (congrArg (x i) (hg i hi))⟩

end BeyondBox.CubicFourier
